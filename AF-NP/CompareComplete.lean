import CompareProblem

/-! Completeness for equality and strict comparison of unrestricted counts. -/
namespace Count.Compare
open TreeTime TapeBridge Reduction

def EqualFibres : Language := problem Eq
def MoreSolutions : Language := problem (· > ·)

/-- The reduction produces two genuine tables, including on negative inputs.
It preserves the relation because both counts have one positive multiplier. -/
theorem reduce_pair {r : Relation} (cancel : ∀ i j m, 0 < m → (r (i*m) (j*m) ↔ r i j))
    {L : Language} (h : ByCounts r L) :
    ∃ a b : Bits → Target, Writes (fun w => pairOf (a w) (b w)) ∧
      ∀ w, L w ↔ problem r (pairOf (a w) (b w)) := by
  obtain ⟨f,g,hf,hg,ok⟩ := h
  obtain ⟨a,b,d,write,law⟩ := balanced hf hg
  refine ⟨a,b,write,fun w => ?_⟩
  have pos : 0 < 6 * 2^d w.length := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  rw [on_pair,(law w).1,(law w).2,cancel _ _ _ pos,ok]

theorem comparison_complete {r : Relation} (bad : ¬ r 0 1)
    (cancel : ∀ i j m, 0 < m → (r (i*m) (j*m) ↔ r i j))
    {classOf : Language → Prop} (spec : ∀ L, classOf L ↔ ByCounts r L) :
    CompleteFor classOf (problem r) := by
  refine ⟨(spec _).mpr (problem_counts r bad),fun L h => ?_⟩
  obtain ⟨a,b,write,ok⟩ := reduce_pair cancel ((spec L).mp h)
  exact ⟨_,write,ok⟩

theorem equal_fibres_complete : CompleteFor CEqP EqualFibres :=
  comparison_complete (r := Eq) (by decide)
    (fun _ _ _ pos => Nat.mul_right_cancel_iff pos) ceqp_counts

theorem more_solutions_complete : CompleteFor PP MoreSolutions :=
  comparison_complete (r := (· > ·)) (by decide)
    (fun _ _ _ pos => Nat.mul_lt_mul_right pos) pp_counts

#print axioms reduce_pair
#print axioms comparison_complete
#print axioms equal_fibres_complete
#print axioms more_solutions_complete
end Count.Compare
