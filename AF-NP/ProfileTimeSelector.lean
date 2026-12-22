import ProfileTimeCycles

/-! Uniform printing of a selector, including pin rows and unused-wire tests. -/
namespace Count.Profile.Selector
open TreeTime CircuitSAT
variable {X : Type} {e : X → TreeTime.D}

private theorem gate_time (a b : X → Net) (side want : Bool) (j : Port)
    (v : X → Net) (f : ∀ t, (v t).V → W (a t) (b t))
    (ok : ∀ t i, (grid (a t) (b t)).v (f t i) =
      D.pair (.bit true) (.pair (.bit side) ((v t).wkey i)))
    (g : ∀ t, Gate (v t).V)
    (h : P e (fun t => gateCode (v t).wkey (g t))) :
    P e (fun t => ((grid (a t) (b t)).v.sum Key.bits)
      (gated (.inl ()) (f t) want (g t) j)) := by
  let tag {u : X → TreeTime.D} (hu : P e u) := ((hu.tagged side).tagged true).tagged false
  let nand := h.fst.eq (P.const e (.bit true))
  have eq (t : X) (z : (v t).V) : ((grid (a t) (b t)).v.sum Key.bits) (.inl (f t z)) =
      D.pair (.bit false) (.pair (.bit true) (.pair (.bit side) ((v t).wkey z))) :=
    congrArg (D.pair (.bit false)) (ok t z)
  cases j with
  | control => exact P.const e (.pair (.bit false) (.pair (.bit false) .nil))
  | desired => exact P.const e (.pair (.bit true) (.bit want))
  | x =>
    have pin := ((h.snd.snd.eq (P.const e (.bit false))).tagged true)
    refine (nand.cond (tag h.snd.fst) pin).cast ?_
    intro t
    cases g t with
    | nand i _ _ => simp only [gated,eq]; rfl
    | pin i c => cases c <;> rfl
  | y =>
    refine (nand.cond (tag h.snd.snd.fst) (P.const e (.pair (.bit true) (.bit true)))).cast ?_
    intro t
    cases g t with
    | nand _ i _ => simp only [gated,eq]; rfl
    | pin => rfl
  | z =>
    refine (nand.cond (tag h.snd.snd.snd) (tag h.snd.fst)).cast ?_
    intro t
    cases g t <;> simp only [gated,eq] <;> rfl

private def qs (v : Net) := GraphSAT.combine v.wires v.gates
private def qk (v : Net) := v.wkey.sum v.gkey

private theorem indices (v : X → Net) (h : P e (fun x => (v x).code)) :
    P e (fun x => (qk (v x)).pack (qs (v x)).xs) :=
  P.combine (fun x => (v x).wkey) (fun x => (v x).gkey) (fun x => (v x).wires)
    (fun x => (v x).gates) h.fst
    (P.keys (fun x => (v x).gkey) (fun x => (v x).gates) (fun x => (v x).row) h.snd)

private theorem side_time (a b : X → Net) (side : Bool) (j : Port)
    (v : X → Net) (f : ∀ t, (v t).V → W (a t) (b t))
    (ok : ∀ t i, (grid (a t) (b t)).v (f t i) =
      D.pair (.bit true) (.pair (.bit side) ((v t).wkey i)))
    (h : P e (fun t => (v t).code)) :
    P e (fun t => D.list ((qs (v t)).xs.map (fun i =>
      D.pair (.pair (.bit side) (qk (v t) i)) (((grid (a t) (b t)).v.sum Key.bits)
        (rows (v t) (.inl ()) (f t) side i j))))) := by
  apply P.blocks (fun t => (v t).wires) (fun t => (v t).gates)
    (fun t i => D.pair (.pair (.bit side) (qk (v t) i))
      (((grid (a t) (b t)).v.sum Key.bits) (rows (v t) (.inl ()) (f t) side i j)))
  · apply P.map (fun t => (v t).wires.xs) (fun t => (v t).wkey.code) _ h.fst
    intro Y r u i _ hi
    exact ((hi.tagged false).tagged side).pair (gate_time (a ∘ r) (b ∘ r) side (!side)
      j (v ∘ r) (fun y => f (r y)) (fun y => ok (r y)) (fun y => .pin (i y) false)
      ((hi.pair (P.const u (.bit false))).tagged false))
  · apply P.map (fun t => (v t).gates.xs)
      (fun t i => D.pair ((v t).gkey i) ((v t).row i)) _ h.snd
    intro Y r u i _ hi
    exact ((hi.fst.tagged true).tagged side).pair (gate_time (a ∘ r) (b ∘ r) side side
      j (v ∘ r) (fun y => f (r y)) (fun y => ok (r y))
      (fun y => (v (r y)).network.gate (i y)) hi.snd)

theorem net_time (a b : X → Net)
    (ha : P e (fun t => (a t).code)) (hb : P e (fun t => (b t).code)) :
    P e (fun t => (net (a t) (b t)).code) := by
  let c (t : X) := grid (a t) (b t)
  apply Grid.emit block c
  constructor
  · exact P.combine (fun _ => Key.unit) (fun t => (a t).wkey.sum (b t).wkey)
      (fun _ => single) (fun t => GraphSAT.combine (a t).wires (b t).wires)
      (P.const e (Key.unit.pack single.xs))
      (P.combine (fun t => (a t).wkey) (fun t => (b t).wkey)
        (fun t => (a t).wires) (fun t => (b t).wires) ha.fst hb.fst)
  · exact P.combine (fun t => qk (a t)) (fun t => qk (b t)) (fun t => qs (a t)) (fun t => qs (b t)) (indices a ha) (indices b hb)
  · intro Y r u i hu hi j
    let row (t : X) (k : (c t).Q) := ((c t).v.sum Key.bits) ((c t).arg k j)
    have htab : P e (fun t => (c t).q.tab (c t).qs.xs (row t)) := by
      exact P.blocks (fun t => qs (a t)) (fun t => qs (b t)) (fun t k => D.pair ((c t).q k) (row t k))
        (side_time a b false j a (fun t => left (a t) (b t)) (fun _ _ => rfl) ha)
        (side_time a b true j b (fun t => right (a t) (b t)) (fun _ _ => rfl) hb)
    exact P.lookup (fun y => (c (r y)).q) (fun y => (c (r y)).qs)
      (fun y => row (r y)) i (htab.pull r hu) hi

theorem copies_time (a : X → Net) (h : P e (fun t => (a t).code)) (k : Nat) :
    P e (fun t => (copies (a t) k).code) := by
  induction k with
  | zero => exact P.const e impossible.code
  | succ k ih => exact net_time (fun t => copies (a t) k) a ih h

theorem marks_time (a b : X → Net) :
    P e (fun t => (net (a t) (b t)).wkey.pack [mark (a t) (b t)]) :=
  P.const e (D.list [.pair (.bit false) (.pair (.bit false) (.pair (.bit false) .nil))])

#print axioms net_time
end Count.Profile.Selector
