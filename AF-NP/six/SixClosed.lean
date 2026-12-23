import SixComplete
import SixNative

/-! Optional compiler-backed conclusions. The extra axiom used by
native_decide is visible in each of the three axiom reports below. -/
namespace Six.Native

theorem realization : Six.Realization := Six.realization passed

theorem classification : Six.Rectangle := Six.classification passed

theorem universal (a b c d e f : Nat) :
    ∃ (n : Nat) (C : Lift.Perm (Fin n)),
      0 < n ∧ n = 207*a+216*b+186*c+168*d+156*e+138*f+
        (if a+b+c+d+e+f = 0 then 204 else 0) ∧
      Completion.cycles C.f (List.ofFn id) + 6 = n ∧
      ∀ i j, Bilinear.coefficient C i j = value a b c d e f i j :=
  Six.universal (covered passed) a b c d e f

#print axioms realization
#print axioms classification
#print axioms universal
end Six.Native
