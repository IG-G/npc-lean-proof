import DegreeComplete

/-! Small tests using explicit tables, independently of the reduction. -/
namespace Count.Compare.Degree
open TreeTime DefinitionAudit

private def triple (x y z : Fin 3) : Fin 3 → Fin 3 :=
  fun i => if i = 0 then x else if i = 1 then y else z

private theorem empty_three : multiplicity (Binary.encode [0,1,2]) = 0 := by
  have b : Bij (@id (Fin 3)) := ⟨fun _ _ h => h,fun i => ⟨i,rfl⟩⟩
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨r,bij,eq⟩ := (DefinitionAudit.on_table (by decide) id b _ (Binary.parse_encode _)).mp
    ((positive_iff _).mp pos)
  have no : ∀ x y z : Fin 3, let s := triple x y z
      Function.Injective s → ¬ ∀ i, i = s (s (predMod (by decide) (s i))) := by
    unfold Function.Injective
    decide
  have rep : triple (r 0) (r 1) (r 2) = r := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h | h | h <;> subst i <;> rfl
  have impossible := no (r 0) (r 1) (r 2)
  rw [rep] at impossible
  exact impossible bij.1 eq

/-- A tie at zero, a strict inequality in one direction, and a strict
inequality rejected because the two degrees differ. -/
theorem examples :
    let a := Binary.encode [0,1,2]
    let b := Binary.encode [2,0,1]
    let c := Binary.encode [0]
    multiplicity a = 0 ∧ EqualFibres (frame a a) ∧ ¬ MoreSolutions (frame a a) ∧
    MoreSolutions (frame b a) ∧ ¬ MoreSolutions (frame a b) ∧
    ¬ EqualFibres (frame b a) ∧ Compare.MoreSolutions (frame b c) ∧
    ¬ MoreSolutions (frame b c) ∧ ¬ EqualFibres (frame [] []) := by
  intro a b c
  have x : canonical a = true := by unfold a; decide +kernel
  have y : canonical b = true := by unfold b; decide +kernel
  have z : canonical c = true := by unfold c; decide +kernel
  have empty : multiplicity a = 0 := empty_three
  have big : multiplicity b = 3 := by
    rw [show b = [true,true,true,false,false,false,true,true,false] by
      unfold b; decide +kernel]
    exact Audit.example_three
  have small : multiplicity c = 1 := by
    rw [show c = [false] by unfold c; decide +kernel]
    exact one_count
  have aa : aligned (frame a a) = true := by unfold a; decide +kernel
  have ba : aligned (frame b a) = true := by unfold a b; decide +kernel
  have bc : aligned (frame b c) ≠ true := by unfold b c; decide +kernel
  have bad : valid (frame [] []) ≠ true := by decide
  unfold EqualFibres MoreSolutions Compare.MoreSolutions
  refine ⟨empty,?_,?_,?_,?_,?_,?_,?_,reject bad _⟩
  · exact (spec _ _).mpr ⟨aa,(on_words Eq x x).mpr rfl⟩
  · exact fun h => (Nat.lt_irrefl _) ((on_words (· > ·) x x).mp ((spec _ _).mp h).2)
  · apply (spec _ _).mpr
    exact ⟨ba,(on_words _ y x).mpr (by rw [big,empty]; decide)⟩
  · rw [spec,on_words _ x y,empty,big]
    exact fun h => (by decide : ¬ (0 > 3)) h.2
  · rw [spec,on_words _ y x,big,empty]
    exact fun h => (by decide : (3 : Nat) ≠ 0) h.2
  · rw [on_words _ y z,big,small]
    decide
  · exact fun h => bc ((spec _ _).mp h).1

#print axioms examples
end Count.Compare.Degree
