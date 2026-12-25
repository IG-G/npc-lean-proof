import NetworkTime
import ListTime

/-! Uniform translations between arbitrary Boolean networks and 3-SAT.
All variable and gate identifiers travel through the computed lists.
The translations do not inspect or assume a satisfying assignment. -/
namespace TreeTime
open CircuitSAT GraphSAT GraphSAT.Pos
variable {X : Type} {e : X → D}

namespace P

/-- Process a list in triples indexed by the three literal positions. -/
theorem triples {A : X → Type} (l : ∀ x, Lift.Cover (A x)) (enc : ∀ x, A x → D)
    (out : ∀ x, A x × Pos → D)
    (h : P e (fun x => D.list ((l x).xs.map (enc x))))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, A (r y)),
      P u (fun y => e (r y)) → P u (fun y => enc (r y) (i y)) →
      ∀ p : Pos, P u (fun y => out (r y) (i y,p))) :
    P e (fun x => D.list ((GraphSlots.cross (l x) positions).xs.map (out x))) := by
  simp only [GraphSlots.cross,List.map_flatMap]
  apply flatMap (fun x => (l x).xs) enc _ h
  intro Y r u i he hi
  have b := body r u i he hi
  exact (b left).pair ((b mid).pair ((b right).pair (const u .nil)))

/-- Emit tagged blocks in the order of the sum cover. -/
theorem blocks {A B : X → Type} (l : ∀ x, Lift.Cover (A x)) (r : ∀ x, Lift.Cover (B x))
    (out : ∀ x, (A x ⊕ B x) → D)
    (h : P e (fun x => D.list ((l x).xs.map (fun i => out x (.inl i)))))
    (k : P e (fun x => D.list ((r x).xs.map (fun i => out x (.inr i))))) :
    P e (fun x => D.list ((GraphSAT.combine (l x) (r x)).xs.map (out x))) := by
  simp only [GraphSAT.combine, List.map_append, List.map_map]
  exact h.append k

end P

namespace Net

private def gateRow {V : Type} (k : Key V) (g : Gate V) (i : Pos) :=
  let f (j : Pos) := (k.prod Key.bits) (g.clauses i j)
  D.pair (f left) (.pair (f mid) (f right))

private def isNand {V : Type} : Gate V → Bool
  | .nand _ _ _ => true
  | .pin _ _ => false

private theorem putClause {V : X → Type} (k : ∀ x, Key (V x)) (g : ∀ x, Gate (V x))
    (h : P e (fun x => gateCode (k x) (g x))) (p : Pos) :
    P e (fun x => gateRow (k x) (g x) p) := by
  have tag : P e (fun x => D.bit (isNand (g x))) :=
    h.fst.cast (fun x => by cases g x <;> rfl)
  let yes := P.const e (D.bit true)
  let no := P.const e (D.bit false)
  let a := h.snd.fst
  let b := h.snd.snd.fst
  let c := h.snd.snd.snd
  let sign := (h.snd.snd.eq no)
  let pin := a.pair sign
  let row := pin.pair (pin.pair pin)
  cases p
  · apply (tag.cond ((a.pair yes).pair ((b.pair yes).pair (c.pair yes))) row).cast
    intro x
    cases g x with
    | nand => rfl
    | pin i v => cases v <;> rfl
  · apply (tag.cond ((a.pair no).pair ((c.pair no).pair (c.pair no))) row).cast
    intro x
    cases g x with
    | nand => rfl
    | pin i v => cases v <;> rfl
  · apply (tag.cond ((b.pair no).pair ((c.pair no).pair (c.pair no))) row).cast
    intro x
    cases g x with
    | nand => rfl
    | pin i v => cases v <;> rfl

theorem emit (a : X → Net) (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).cnf.code) := by
  apply P.pair h.fst
  refine P.triples (fun x => (a x).gates)
    (fun x i => .pair ((a x).gkey i) ((a x).row i))
    (fun x p => .pair ((a x).cnf.q p) ((a x).cnf.row p)) h.snd ?_
  intro Y r u i _ hi p
  exact (hi.fst.pair (P.const u (Key.pos p))).pair
    (putClause (fun y => (a (r y)).wkey) (fun y => (a (r y)).network.gate (i y)) hi.snd p)

#print axioms emit
end Net
namespace P

theorem tagged {a : X → D} (h : P e a) (b : Bool) :
    P e (fun x => D.pair (.bit b) (a x)) := (P.const e (.bit b)).pair h

theorem nand {a b c : X → D} (x : P e a) (y : P e b) (z : P e c) :
    P e (fun i => D.pair (.bit true) (.pair (a i) (.pair (b i) (c i)))) :=
  (x.pair (y.pair z)).tagged true

end P

namespace CNF

private theorem putNeg {a : X → CNF} {i : ∀ x, (a x).Q} (p : Pos)
    (h : P e (fun x => (a x).lit (i x) p)) :
    P e (fun x => (a x).net.wkey ((a x).neg (i x) p)) := by
  refine (h.fst.pair (h.snd.eq (P.const e (.bit false)))).tagged false |>.cast ?_
  intro x
  change D.pair _ (D.pair _ (D.bit (decide
    (D.bit ((a x).f (i x) p).2 = D.bit false)))) =
    D.pair _ (D.pair _ (D.bit (!((a x).f (i x) p).2)))
  cases ((a x).f (i x) p).2 <;> rfl

theorem emit (a : X → CNF) (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).net.code) := by
  let src (x : X) (i : (a x).Q) := D.pair ((a x).q i) ((a x).row i)
  apply P.pair
  · apply P.blocks (fun x => GraphSlots.cross (a x).vars GraphSlots.bits)
      (fun x => GraphSlots.cross (a x).clauses positions) (fun x => (a x).net.wkey.code)
    · simp only [GraphSlots.cross,List.map_flatMap]
      apply P.flatMap (fun x => (a x).vars.xs) (fun x => (a x).v.code) _ h.fst
      intro Y r u i _ hi
      let wire (b : Bool) := (hi.pair (P.const u (.bit b))).tagged false
      exact (wire false).pair ((wire true).pair (P.const u .nil))
    · apply P.triples (fun x => (a x).clauses) src _ h.snd
      intro Y r u i _ hi p
      exact (hi.fst.pair (P.const u (Key.pos p))).tagged true
  · apply P.blocks (fun x => (a x).vars)
      (fun x => combine (GraphSlots.cross (a x).clauses positions) (a x).clauses)
      (fun x i => .pair ((a x).net.gkey i) ((a x).net.row i))
    · apply P.map (fun x => (a x).vars.xs) (fun x => (a x).v.code) _ h.fst
      intro Y r u i _ hi
      let wire (b : Bool) := (hi.pair (P.const u (.bit b))).tagged false
      exact (hi.tagged false).pair ((wire false).nand (wire false) (wire true))
    · apply P.blocks (fun x => GraphSlots.cross (a x).clauses positions) (fun x => (a x).clauses)
        (fun x i => .pair ((a x).net.gkey (.inr i)) ((a x).net.row (.inr i)))
      · apply P.triples (fun x => (a x).clauses) src _ h.snd
        intro Y r u i _ hi p
        let key (j : Pos) := hi.fst.pair (P.const u (Key.pos j))
        let wire (j : Pos) := (key j).tagged true
        have l := putNeg (a := a ∘ r) (i := i) left hi.snd.fst
        have k := putNeg (a := a ∘ r) (i := i) mid hi.snd.snd.fst
        have t := putNeg (a := a ∘ r) (i := i) right hi.snd.snd.snd
        apply P.pair (((key p).tagged false).tagged true)
        cases p
        · exact l.nand k (wire left)
        · exact (wire left).nand (wire left) (wire mid)
        · exact (wire mid).nand t (wire right)
      · apply P.map (fun x => (a x).clauses.xs) src _ h.snd
        intro Y r u i _ hi
        let wire := (hi.fst.pair (P.const u (Key.pos right))).tagged true
        exact ((hi.fst.tagged true).tagged true).pair
          ((wire.pair (P.const u (.bit true))).tagged false)

#print axioms emit
end CNF

theorem NP_iff (e : X → D) (L : X → Prop) :
    NP e L ↔ ∃ f : X → CNF, P e (fun x => (f x).code) ∧ ∀ x, L x ↔ GraphSAT.Sat (f x).f := by
  constructor
  · rintro ⟨a,h,ok⟩
    exact ⟨fun x => (a x).cnf, Net.emit a h, fun x => (ok x).trans (a x).correct⟩
  · rintro ⟨a,h,ok⟩
    exact ⟨fun x => (a x).net, CNF.emit a h, fun x => (ok x).trans (a x).net_correct⟩

#print axioms NP_iff
end TreeTime
