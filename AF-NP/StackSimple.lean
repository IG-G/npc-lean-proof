import StackCopy
import StackPrims

/-!
Straight-line tree operations in the bit-stack language. When two
subprograms use the same input, the first one operates on a copy while
the original is preserved. The second runs with the first result saved.
All scratch registers are empty at the boundary of each compiled program.
-/
namespace TreeTime.Stack

private theorem output_le (p : Prog) (x : D) : (p.eval x).size ≤ p.bound.val x.size :=
  Nat.le_trans (Nat.le_add_left _ _) (p.cost_bound x)

theorem built_arg : Built .arg :=
  ⟨.skip, .lit 1, trivial, fun _ => .skip _⟩

theorem built_nil : Built .nil := by
  refine ⟨clear ;; .push 0 false, Poly.lit 2 * Poly.X + Poly.lit 2, ⟨clear_det,trivial⟩, ?_⟩
  intro x
  have p := Run.push 0 false ([] ::: empty)
  rw [cons_zero,put_zero] at p
  exact ((clear_run x.bits empty).seq p).mono (by simp [Poly.val, Nat.add_assoc])

theorem built_comp {p q : Prog} (a : Built p) (b : Built q) : Built (.comp p q) := by
  obtain ⟨u,i,du,hu⟩ := a
  obtain ⟨v,j,dv,hv⟩ := b
  refine ⟨v ;; u, j + q.bound.subst i, ⟨dv,du⟩, ?_⟩
  intro x
  refine ((hv x).seq (hu (q.eval x))).mono ?_
  rw [Poly.val_add,Poly.val_subst]
  exact Nat.add_le_add_left (i.mono (output_le q x)) _

private theorem both {p q : Prog} (a : Built p) (b : Built q) :
    ∃ (c : Cmd) (t : Poly), c.Det ∧ ∀ x : D,
      Run c (x.bits ::: empty) ((p.eval x).bits ::: (q.eval x).bits ::: empty)
        (t.val x.size) := by
  obtain ⟨u,i,du,hu⟩ := a
  obtain ⟨v,j,dv,hv⟩ := b
  refine ⟨clone 0 1 2 3 ;; u.shift ;; swap ;; v.shift,
    i + j + Poly.lit 33 * Poly.X + Poly.lit 20 * p.bound + Poly.lit 13,
    ⟨clone_det ..,du.shift,swap_det,dv.shift⟩,?_⟩
  intro x
  have e := swap_run x.bits (p.eval x).bits empty
  simp only [cons_empty] at e
  have l := Run.shift x.bits (hu x)
  have r := Run.shift (p.eval x).bits (hv x)
  refine ((dup_run x.bits).seq (l.seq (e.seq r))).mono ?_
  have := output_le p x
  simp only [D.bits_length,Poly.val]
  omega

theorem built_pair {p q : Prog} (a : Built p) (b : Built q) : Built (.pair p q) := by
  obtain ⟨c,t,dc,hc⟩ := both a b
  refine ⟨c ;; join,t + Poly.lit 16 * (p.bound + q.bound) + Poly.lit 5,⟨dc,join_det⟩,?_⟩
  intro x
  refine ((hc x).seq (join_run _ _)).mono ?_
  have := output_le p x
  have := output_le q x
  simp only [Poly.val]
  omega

private theorem eq_trees (a b : D) :
    Run eqCmd (a.bits ::: b.bits ::: empty) ((D.bit (decide (a = b))).bits ::: empty)
      (16 * (a.size + b.size) + 16) := by
  have iff : a.bits = b.bits ↔ a = b := ⟨fun h => D.bits_inj h,congrArg D.bits⟩
  simpa only [iff,D.bits_length,cons_empty] using eqCmd_run a.bits b.bits empty

theorem built_eq {p q : Prog} (a : Built p) (b : Built q) : Built (.eq p q) := by
  obtain ⟨c,t,dc,hc⟩ := both a b
  refine ⟨c ;; eqCmd,t + Poly.lit 16 * (p.bound + q.bound) + Poly.lit 16,
    ⟨dc,eqCmd_det⟩,?_⟩
  intro x
  refine ((hc x).seq (eq_trees _ _)).mono ?_
  have := output_le p x
  have := output_le q x
  simp only [Poly.val]
  omega

private def leftCmd : Cmd := .cond 0 (some true) (.pop 0 ;; splitCmd ;; clear.shift) .skip
private def rightCmd : Cmd := .cond 0 (some true) (.pop 0 ;; gatherCmd false) .skip

private theorem pop_pair (a b : D) :
    Run (.pop 0) ((D.pair a b).bits ::: empty) ((a.bits ++ b.bits) ::: empty) 1 := by
  simpa [D.bits] using Run.pop 0 ((D.pair a b).bits ::: empty)

private theorem left_run (a : D) :
    Run leftCmd (a.bits ::: empty) (a.fst.bits ::: empty) (66*a.size + 35) := by
  cases a with
  | nil => exact Run.mono (.no (by decide) (.skip _)) (by decide)
  | pair a b =>
    have cut := splitCmd_run a b.bits empty
    have drop := Run.shift a.bits (clear_run b.bits empty)
    simp only [cons_empty,D.bits_length] at cut drop
    exact Run.mono (.yes rfl ((pop_pair a b).seq (cut.seq drop))) (by simp only [D.size]; omega)

private theorem right_run (a : D) :
    Run rightCmd (a.bits ::: empty) (a.snd.bits ::: empty) (5*a.size + 4) := by
  cases a with
  | nil => exact Run.mono (.no (by decide) (.skip _)) (by decide)
  | pair a b =>
    have cut := gatherCmd_run false a b.bits [] empty
    simp only [cons_empty,Bool.false_eq_true,↓reduceIte] at cut
    exact Run.mono (.yes rfl ((pop_pair a b).seq cut)) (by simp only [D.size]; omega)

theorem built_fst {p : Prog} (a : Built p) : Built (.fst p) := by
  obtain ⟨u,i,du,hu⟩ := a
  refine ⟨u ;; leftCmd,i + Poly.lit 66 * p.bound + Poly.lit 35,
    ⟨du,⟨trivial,splitCmd_det,clear_det.shift⟩,trivial⟩,?_⟩
  intro x
  refine ((hu x).seq (left_run _)).mono ?_
  have := output_le p x
  simp only [Poly.val]
  omega

theorem built_snd {p : Prog} (a : Built p) : Built (.snd p) := by
  obtain ⟨u,i,du,hu⟩ := a
  refine ⟨u ;; rightCmd,i + Poly.lit 5 * p.bound + Poly.lit 4,
    ⟨du,⟨trivial,gatherCmd_det false⟩,trivial⟩,?_⟩
  intro x
  refine ((hu x).seq (right_run _)).mono ?_
  have := output_le p x
  simp only [Poly.val]
  omega

/-- The conditional compares the entire test result to the true tree.
A different pair has the same first bit and must take the false branch. -/
theorem built_branch {p q r : Prog} (a : Built p) (b : Built q) (c : Built r) :
    Built (.branch p q r) := by
  obtain ⟨test,t,dt,ht⟩ := both (built_eq a (built_pair built_nil built_nil)) built_arg
  obtain ⟨u,i,du,hu⟩ := b
  obtain ⟨v,j,dv,hv⟩ := c
  let reset := clear ;; up
  have det : reset.Det := ⟨clear_det,up_det⟩
  refine ⟨test ;; .cond 0 (some true) (reset ;; u) (reset ;; v),
    t + i + j + Poly.lit 8 * Poly.X + Poly.lit 10,⟨dt,⟨det,du⟩,det,dv⟩,?_⟩
  intro x
  have reset_ok (flag : Bool) : Run reset ((D.bit flag).bits ::: x.bits ::: empty)
      (x.bits ::: empty) (8*x.size+9) := by
    have w := up_run [] x.bits empty
    simp only [List.append_nil,cons_empty,D.bits_length] at w
    refine ((clear_run _ _).seq w).mono ?_
    cases flag <;> simp only [D.bits_length,D.bit,D.size] <;> omega
  have tst : Run test (x.bits ::: empty)
      ((D.bit (decide (p.eval x = D.bit true))).bits ::: x.bits ::: empty) (t.val x.size) :=
    ht x
  rw [Prog.eval]
  by_cases h : p.eval x = D.bit true
  · rw [decide_eq_true h] at tst
    rw [ite_eq_left h]
    refine Run.mono (.seq tst (.yes rfl ((reset_ok true).seq (hu x)))) ?_
    simp only [Poly.val]
    omega
  · rw [decide_eq_false h] at tst
    rw [ite_eq_right h]
    refine Run.mono (.seq tst (.no (by simp [D.bits]) ((reset_ok false).seq (hv x)))) ?_
    simp only [Poly.val]
    omega

#print axioms built_arg
#print axioms built_nil
#print axioms built_pair
#print axioms built_fst
#print axioms built_snd
#print axioms built_eq
#print axioms built_branch
#print axioms built_comp
end TreeTime.Stack
