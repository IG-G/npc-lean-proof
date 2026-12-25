import DegreeProblem
import DegreeLift

/-! Equality and strict comparison for two permutations of the same
positive degree. The reduction produces such a pair on every input. -/
namespace Count.Compare.Degree
open TreeTime TapeBridge Reduction Pad

/-- Two arbitrary #P functions, with a common positive multiplier and
one physical degree on each input. Neither count has to be positive. -/
theorem balanced {f g : FunctionOnWords} (hf : SharpP f) (hg : SharpP g) :
    ∃ (a b : Bits → Target) (d : Nat → Nat),
      Writes (fun w => pairOf (a w) (b w)) ∧ ∀ w,
        (a w).degree = (b w).degree ∧
        multiplicity (printed (a w)) = f w * (6 * 2^d w.length) ∧
        multiplicity (printed (b w)) = g w * (6 * 2^d w.length) := by
  obtain ⟨h,hh,lo,hi⟩ := select_sharp hf hg
  obtain ⟨net,program,size,shape⟩ := uniform_shape hh
  obtain ⟨z,hz,gen,factor⟩ := ready_program net program
  let d (n : Nat) := exponent (net (false :: List.replicate n false))
  let t (tag : Bool) (w : Bits) := z (tag :: w)
  have ready (tag : Bool) (w : Bits) : Ready (t tag w) := hz _
  have make (tag : Bool) : P word (fun w => (t tag w).code) :=
    gen.pull (List.cons tag) (prefix_time tag)
  let out (tag : Bool) (w : Bits) :=
    (padded (t tag w) (t (!tag) w) tag (ready tag w)).target
  have print (tag : Bool) : P word (fun w => word (printed (out tag w))) :=
    print_padded _ _ tag (ready tag) (make tag) (make (!tag))
  have law (tag : Bool) (w : Bits) :
      multiplicity (printed (out tag w)) = h (tag :: w) * (6 * 2^d w.length) := by
    have same : exponent (net (tag :: w)) = d w.length := shape _ _ (by simp)
    unfold out
    rw [count_preserved _ _ _ _ (ready (!tag) w)]
    unfold t
    rw [factor,(size _).eq,same]
  refine ⟨out false,out true,d,write_word _ (frame_time (print false) (print true)),?_⟩
  intro w
  rw [law,law,lo,hi]
  exact ⟨equal_degree _ _ (ready false w) (ready true w),rfl,rfl⟩

theorem reduce_pair {r : Relation} (cancel : ∀ i j m, 0 < m → (r (i*m) (j*m) ↔ r i j))
    {L : Language} (h : ByCounts r L) :
    ∃ a b : Bits → Target, Writes (fun w => pairOf (a w) (b w)) ∧
      ∀ w, (a w).degree = (b w).degree ∧ (L w ↔ problem r (pairOf (a w) (b w))) := by
  obtain ⟨f,g,hf,hg,ok⟩ := h
  obtain ⟨a,b,d,write,law⟩ := balanced hf hg
  refine ⟨a,b,write,fun w => ⟨(law w).1,?_⟩⟩
  have pos : 0 < 6 * 2^d w.length := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  rw [on_pair,(law w).2.1,(law w).2.2,cancel _ _ _ pos,ok]
  exact (and_iff_right (law w).1).symm

theorem comparison_complete {r : Relation} (bad : ¬ r 0 1)
    (cancel : ∀ i j m, 0 < m → (r (i*m) (j*m) ↔ r i j))
    {classOf : Language → Prop} (spec : ∀ L, classOf L ↔ ByCounts r L) :
    CompleteFor classOf (problem r) := by
  refine ⟨(spec _).mpr (problem_counts r bad),fun L h => ?_⟩
  obtain ⟨a,b,write,ok⟩ := reduce_pair cancel ((spec L).mp h)
  exact ⟨_,write,fun w => (ok w).2⟩

theorem equal_fibres_complete : CompleteFor CEqP EqualFibres :=
  comparison_complete (r := Eq) (by decide)
    (fun _ _ _ pos => Nat.mul_right_cancel_iff pos) ceqp_counts

theorem more_solutions_complete : CompleteFor PP MoreSolutions :=
  comparison_complete (r := (· > ·)) (by decide)
    (fun _ _ _ pos => Nat.mul_lt_mul_right pos) pp_counts

theorem half_complete : CompleteFor (HalfTest Eq) EqualFibres := by
  rw [show HalfTest Eq = CEqP from funext (fun L => propext (ceqp_iff_half L).symm)]
  exact equal_fibres_complete

theorem majority_complete : CompleteFor (HalfTest (· > ·)) MoreSolutions := by
  rw [show HalfTest (· > ·) = PP from funext (fun L => propext (pp_iff_majority L).symm)]
  exact more_solutions_complete

#print axioms balanced
#print axioms reduce_pair
#print axioms comparison_complete
#print axioms equal_fibres_complete
#print axioms more_solutions_complete
#print axioms half_complete
#print axioms majority_complete
end Count.Compare.Degree
