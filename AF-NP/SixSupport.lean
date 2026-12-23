import BilinearFive

/-! Numerical support in Section 2 for arbitrary targets. This module
does not use any of the twelve-marker construction or its certificates. -/
namespace Six
open Count.Profile (genus_exact)
open Bilinear (coefficient numerical_support weight thirds_le one_exception cube_split)

variable {n : Nat} {C : Lift.Perm (Fin n)}

/-- Any positive corner forces defect at least six. At the minimum
defect it forces divisibility of the physical degree by three. -/
theorem corner_min (hn : 0 < n) (corner : 0 < coefficient C 2 1) :
    Completion.cycles C.f (Lift.Cover.fin n).xs + 6 ≤ n ∧
    (Completion.cycles C.f (Lift.Cover.fin n).xs + 6 = n → n % 3 = 0) := by
  obtain ⟨r,h,_,eq,res,_⟩ := numerical_support hn corner
  exact ⟨by omega, fun _ => res (by omega)⟩

/-- At defect six in degree divisible by three, the support lies in
the three by two rectangle with lower left corner at the origin. -/
theorem support_six (hn : 0 < n)
    (defect : Completion.cycles C.f (Lift.Cover.fin n).xs + 6 = n)
    (res : n % 3 = 0) (g t : Nat) (hit : 0 < coefficient C g t) :
    g ≤ 2 ∧ t ≤ 1 := by
  obtain ⟨r,h,le,eq,_,no⟩ := numerical_support hn hit
  have ne : r ≠ t+1 := fun e => no e res
  omega

/-- The upper right coefficient counts exactly the one-cycle solutions. -/
theorem cycle_iff (hn : 0 < n)
    (defect : Completion.cycles C.f (Lift.Cover.fin n).xs + 6 = n)
    (res : n % 3 = 0) (R : Lift.Solutions C.f Lift.physical) :
    Completion.cycles R.val.f (Lift.Cover.fin n).xs = 1 ↔ weight C R.val = (2,1) := by
  have gen := genus_exact hn C R
  rw [cube_split] at gen
  have le := thirds_le (Lift.Cover.fin n) R.val
  have ne : Bilinear.thirds (Lift.Cover.fin n) R.val + 1 ≠
      Completion.cycles R.val.f (Lift.Cover.fin n).xs := by
    intro eq
    have exc := one_exception (Lift.Cover.fin n) R.val eq
    have len : (Lift.Cover.fin n).xs.length = n := List.length_ofFn
    rw [len] at exc
    exact exc res
  simp only [weight, Prod.mk.injEq]
  omega

#print axioms corner_min
#print axioms support_six
#print axioms cycle_iff
end Six
