import CountWords

/-!
Build the usual square on a framed word with a zero certificate. Keep
the site list and add one wire per certificate position. Only probes
of input bits inside that prefix change from constants to wires.
-/
namespace Count
open TreeTime TreeTime.TapeMachine

private theorem outside {X : Type} {e : X → D} {b j : X → Nat}
    (n : P e (fun x => D.num (b x))) (pos : P e (fun x => D.num (j x))) :
    P e (fun x => D.bit (decide (b x ≤ j x))) := by
  have tail := dropTime (l := fun x => List.replicate (b x) D.nil) n pos
  exact tail.length.isZero.cast (fun x => by simp [Nat.sub_eq_zero_iff_le])

variable {S A : Type} (m : TapeMachine S A) [DecidableEq S] [DecidableEq A]

private theorem bit_probe (w : List Bool) (b t : Nat) (s : Site t) :
    let old := m.square t (frame w (List.replicate b false))
    let grid := queryGrid m w b t
    (if decide (b ≤ s.2.val) then (old.v.sum Key.bits) (old.arg s .bit)
     else D.pair (.bit false) (.pair (.bit false) (.num s.2.val))) =
      (grid.v.sum Key.bits) (grid.arg s .bit) := by
  by_cases lt : s.2.val < b
  · simp only [queryGrid,lt,decide_eq_false (Nat.not_le.mpr lt),Bool.false_eq_true,
      ↓reduceIte,↓reduceDIte]
    rfl
  · simp only [queryGrid,lt,decide_eq_true (Nat.le_of_not_lt lt),↓reduceIte,↓reduceDIte]
    rfl

theorem query_uniform (p q : Poly) :
    Grid.Uniform word (fun w : List Bool => queryGrid m w (p.val w.length)
      (q.val (frame w (List.replicate (p.val w.length) false)).length)) := by
  let b (w : List Bool) := p.val w.length
  let dummy (w : List Bool) := frame w (List.replicate (b w) false)
  let square (w : List Bool) := m.square (q.val (dummy w).length) (dummy w)
  have n := polyTime p CircuitTime.wordLength
  have zeros : P word (fun w => word (List.replicate (b w) false)) :=
    n.cast (fun w => by simp [word,D.num,b])
  have input : P word (fun w => word (dummy w)) := frame_time (w := id) (P.arg word) zeros
  have base := m.uniform q
  refine ⟨?_,base.sites.pull dummy input,?_⟩
  · exact P.combine (fun w => Key.fin (b w)) (fun w => (square w).v)
      (fun w => Lift.Cover.fin (b w)) (fun w => (square w).vs) n.range
      (base.vars.pull dummy input)
  · intro Y r u i hu hi j
    have old := base.read (dummy ∘ r) u i (input.pull r hu) hi j
    cases j with
    | bit =>
      have pos : P u (fun y => D.num (i y).2.val) := hi.snd
      have after := outside (n.pull r hu) pos
      exact (after.cond old ((pos.tagged false).tagged false)).cast
        (fun y => bit_probe m (r y) (b (r y)) _ (i y))
    | choice | atCell => exact (old.snd.tagged true).tagged false
    | _ => exact old

#print axioms query_uniform
end Count
