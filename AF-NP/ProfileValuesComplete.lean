import ProfileMember
import ProfileTimeMetric
import ProfileTimeTwo

/-! Complexity of exact coefficients and fixed rational evaluations on
binary words. The integer output for a/b is b^n times the evaluation. -/
namespace Count.Profile
open TreeTime TapeBridge Evaluation Compare Emit

theorem coefficient_complete : SharpPComplete coefficient := by
  refine ⟨coefficient_member,fun f hf => ?_⟩
  obtain ⟨t,B,E,h,hB,hE,_,ok⟩ := mono hf
  have zero : P word (fun _ => D.num 0) := P.const word _
  refine natural_metric (q := fun w => indexed (t w) (B w)) (d := 1) (b := 1)
    (by decide) (by decide) (frame_time h (bits_time B hB)) hE
    (U := fun _ => 0) (V := fun _ => 0) zero zero ?_
  intro w
  rw [coefficient_on,(ok w).2.first]; simp [scale]

theorem value_complete {d b : Nat} (hd : 0 < d) (hb : 0 < b) :
    SharpPComplete (value d b) := by
  refine ⟨value_member d b,fun f hf => ?_⟩
  obtain ⟨t,B,E,h,hB,hE,hn,ok⟩ := mono hf
  refine natural_metric (q := fun w => printed (t w)) hd hb h hE hB (minus hn hB) ?_
  intro w
  apply Int.ofNat_inj.mp
  rw [value_on,(ok w).2.monomial]
  simp only [scale,factor,Int.natCast_mul,Int.natCast_pow]

private theorem align {n B E d b f g : Nat} {c : Nat → Nat}
    (h : Two c n B (6*2^E) (d*(f+1)) (b*(g+1))) (even : B % 2 = 0) (hb : 0 < b) :
    weighted c n (-(d : Int)) b =
      (scale d b E (B+1) (n-B) : Int) * ((f : Int) - g) := by
  rw [h.negative hb,show ((f+1 : Nat) : Int) - (g+1 : Nat) = (f : Int) - g by omega]
  unfold factor scale
  rw [Int.neg_pow,even,Int.pow_zero,Int.one_mul,Nat.pow_succ d]
  simp only [Int.natCast_mul,Int.natCast_pow]
  ac_rfl

theorem signed_complete {d b : Nat} (hd : 0 < d) (hb : 0 < b) :
    GapPComplete (signed d b) := by
  refine ⟨signed_member d b,?_⟩
  rintro gap ⟨f,g,hf,hg,eq⟩
  obtain ⟨t,B,E,h,hB,hE,hn,ok⟩ := weighted_pair hf hg d b
  refine signed_metric (q := fun w => printed (t w)) hd hb h hE hB.succ (minus hn hB) ?_
  intro w
  rw [signed_on,eq]
  exact align (ok w).2 (ok w).1 hb

theorem positive_integer_complete {d : Nat} (hd : 0 < d) :
    SharpPComplete (value d 1) := value_complete hd (by decide)

theorem negative_integer_complete {d : Nat} (hd : 0 < d) :
    GapPComplete (signed d 1) := signed_complete hd (by decide)

#print axioms coefficient_complete
#print axioms value_complete
#print axioms signed_complete
#print axioms positive_integer_complete
#print axioms negative_integer_complete
end Count.Profile
