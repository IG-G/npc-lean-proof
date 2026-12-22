import ProfileValuesComplete

/-! Simultaneous zero and positivity reductions for each fixed negative
rational, and simultaneous comparisons with the mean on nonempty fibres. -/
namespace Count.Profile
open TreeTime TapeBridge Evaluation Compare Emit

private theorem amp_pos (E : Nat) : 0 < 6*2^E :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem sign_reduction {f g : FunctionOnWords} (hf : SharpP f) (hg : SharpP g)
    {d b : Nat} (hd : 0 < d) (hb : 0 < b) :
    ∃ (t : Bits → Reduction.Target) (B : Bits → Nat), Writes (fun w => printed (t w)) ∧
      ∀ w, (∀ j, 0 < coeff (t w) j ↔ j = B w ∨ j = B w + 1) ∧
        (signTest Eq d b (printed (t w)) ↔ f w = g w) ∧
        (signTest (· > ·) d b (printed (t w)) ↔ g w < f w) := by
  obtain ⟨t,B,E,h,_,_,_,ok⟩ := weighted_pair hf hg d b
  refine ⟨t,B,write_word _ h,fun w => ?_⟩
  obtain ⟨p,hist⟩ := ok w
  obtain ⟨first,second,_,eq,gt⟩ := hist.nonempty_negative hd hb (amp_pos _) p
  refine ⟨?_,(signTest_eq _ _ _).trans eq,(signTest_gt _ _ _).trans gt⟩
  intro j
  constructor
  · intro hj
    by_cases q : j = B w
    · exact .inl q
    · exact .inr (Classical.byContradiction fun z =>
        Nat.ne_of_gt hj (hist.outside j q z))
  · rintro (rfl | rfl)
    · exact first
    · exact second

theorem sign_eq_complete {d b : Nat} (hd : 0 < d) (hb : 0 < b) :
    CompleteFor CEqP (signTest Eq d b) := by
  refine ⟨(ceqp_counts _).mpr (signTest_member _ (by decide) d b),fun L h => ?_⟩
  obtain ⟨f,g,hf,hg,ok⟩ := (ceqp_counts L).mp h
  obtain ⟨t,_,time,eq⟩ := sign_reduction hf hg hd hb
  exact ⟨_,time,fun w => (ok w).trans (eq w).2.1.symm⟩

theorem sign_gt_complete {d b : Nat} (hd : 0 < d) (hb : 0 < b) :
    CompleteFor PP (signTest (· > ·) d b) := by
  refine ⟨(pp_counts _).mpr (signTest_member _ (by decide) d b),fun L h => ?_⟩
  obtain ⟨f,g,hf,hg,ok⟩ := (pp_counts L).mp h
  obtain ⟨t,_,time,eq⟩ := sign_reduction hf hg hd hb
  exact ⟨_,time,fun w => (ok w).trans (eq w).2.2.symm⟩

theorem mean_reduction {f g : FunctionOnWords} (hf : SharpP f) (hg : SharpP g) :
    ∃ (t : Bits → Reduction.Target) (B : Bits → Nat),
      Writes (fun w => ratio (t w) (2*B w+1) 2) ∧ ∀ w,
        0 < mass (coeff (t w)) (t w).degree ∧
        (meanTest Eq (ratio (t w) (2*B w+1) 2) ↔ f w = g w) ∧
        (meanTest (· > ·) (ratio (t w) (2*B w+1) 2) ↔ g w < f w) := by
  obtain ⟨t,B,E,h,hB,_,_,ok⟩ := weighted_pair hg hf 1 1
  have a := (times (a := fun _ => 2) (P.const word _) hB).succ
  have r := frame_time (bits_time _ a) (z := fun _ => bits 2) (P.const word _)
  refine ⟨t,B,write_word _ (frame_time h r),fun w => ?_⟩
  have hist := (ok w).2
  simp only [Nat.one_mul] at hist
  rw [meanTest_on _ _ _ _ (by decide),meanTest_on _ _ _ _ (by decide)]
  exact hist.nonempty_mean (amp_pos _)

theorem mean_eq_complete : CompleteFor CEqP (meanTest Eq) := by
  refine ⟨(ceqp_counts _).mpr (meanTest_member _ (by decide)),fun L h => ?_⟩
  obtain ⟨f,g,hf,hg,ok⟩ := (ceqp_counts L).mp h
  obtain ⟨t,_,time,eq⟩ := mean_reduction hf hg
  exact ⟨_,time,fun w => (ok w).trans (eq w).2.1.symm⟩

theorem mean_gt_complete : CompleteFor PP (meanTest (· > ·)) := by
  refine ⟨(pp_counts _).mpr (meanTest_member _ (by decide)),fun L h => ?_⟩
  obtain ⟨f,g,hf,hg,ok⟩ := (pp_counts L).mp h
  obtain ⟨t,_,time,eq⟩ := mean_reduction hf hg
  exact ⟨_,time,fun w => (ok w).trans (eq w).2.2.symm⟩

#print axioms sign_reduction
#print axioms mean_reduction
#print axioms sign_eq_complete
#print axioms sign_gt_complete
#print axioms mean_eq_complete
#print axioms mean_gt_complete
end Count.Profile
