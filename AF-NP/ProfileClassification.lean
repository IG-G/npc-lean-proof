import ProfileTimeDense
import ProfileComparisons
import ProfileGenusComplete

/-! Interface audit. The functions used in the complexity statements
count ordinary permutations by the exact untruncated genus equation.
The scaled numerator convention is shared by both signs. -/
namespace Count.Profile
open TreeTime TapeBridge Evaluation Compare Member

theorem plain_coefficient (t : Reduction.Target) (j : Nat) :
    Size (Plain.Exact t.positive t.table.f j) (coefficient (indexed t j)) := by
  rw [coefficient_on]; exact Plain.exact_size t j

theorem plain_evaluations (t : Reduction.Target) (d b : Nat) :
    let a (j : Nat) := coefficient (indexed t j)
    (value d b (printed t) : Int) = weighted a t.degree d b ∧
    signed d b (printed t) = weighted a t.degree (-(d : Int)) b ∧
    (signTest Eq d b (printed t) ↔ signed d b (printed t) = 0) ∧
    (signTest (· > ·) d b (printed t) ↔ 0 < signed d b (printed t)) := by
  dsimp only
  rw [show (fun j => coefficient (indexed t j)) = coeff t from funext (coefficient_on t),
    value_on,signed_on]
  exact ⟨rfl,rfl,signTest_eq _ _ _,signTest_gt _ _ _⟩

theorem malformed (w : Bits) (d b : Nat) (r : Relation) :
    ((¬ ∃ t, printed t = w) →
      value d b w = 0 ∧ signed d b w = 0 ∧ ¬ signTest r d b w) ∧
    ((¬ ∃ t j, indexed t j = w) → coefficient w = 0 ∧ ¬ genusTest r w) ∧
    ((¬ ∃ t a k, 0 < k ∧ ratio t a k = w) → ¬ meanTest r w) := by
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · exact ⟨Code.table.invalid 0 _ h,Code.table.invalid 0 _ h,
      fun ⟨t,eq,_⟩ => h ⟨t,eq⟩⟩
  · have no : ¬ ∃ x, Code.idx.put x = w := fun ⟨x,eq⟩ => h ⟨x.1,x.2,eq⟩
    exact ⟨Code.idx.invalid 0 _ no,fun ⟨x,eq,_⟩ => no ⟨x,eq⟩⟩
  · rintro h ⟨⟨t,a,k⟩,eq,_⟩
    exact h ⟨t,a,k.val,k.property,eq⟩

/-- All conclusions use the same binary table, framing and genus convention. -/
theorem classifications {d b : Nat} (hd : 0 < d) (hb : 0 < b) :
    SharpPComplete coefficient ∧ SharpPComplete (value d b) ∧ GapPComplete (signed d b) ∧
    CompleteFor CEqP (signTest Eq d b) ∧ CompleteFor PP (signTest (· > ·) d b) ∧
    CompleteFor CEqP (meanTest Eq) ∧ CompleteFor PP (meanTest (· > ·)) ∧
    Complete (genusTest Eq) ∧ Complete (genusTest (· ≥ ·)) ∧ Complete (genusTest (· ≤ ·)) :=
  ⟨coefficient_complete,value_complete hd hb,signed_complete hd hb,
    sign_eq_complete hd hb,sign_gt_complete hd hb,mean_eq_complete,mean_gt_complete,
    genusTest_eq_complete,genusTest_ge_complete,genusTest_le_complete⟩

#print axioms signedBits_inj
#print axioms plain_coefficient
#print axioms plain_evaluations
#print axioms malformed
#print axioms classifications
end Count.Profile
