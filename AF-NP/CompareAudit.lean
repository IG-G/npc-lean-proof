import CompareComplete
import CompareMajority

/-!
Statement checks. The two sides can have different positive degrees.
Each is an ordinary bijection, encoded as a list of forward images.
Both completeness results also hold for the half-of-all-strings definitions.
-/
namespace Count.Compare
open TreeTime TapeBridge Reduction DefinitionAudit

/-- On any two valid words the comparison uses the full multiplicities.
The two inputs do not need to be reachable. -/
theorem on_words (r : Relation) {x y : Bits} (hx : canonical x = true)
    (hy : canonical y = true) :
    problem r (frame x y) ↔ r (multiplicity x) (multiplicity y) := by
  obtain ⟨a,rfl⟩ := (canonical_iff x).mp hx
  obtain ⟨b,rfl⟩ := (canonical_iff y).mp hy
  exact on_pair r a b

private theorem read {n : Nat} (h : 0 < n) (c : Fin n → Fin n) (b : Bij c) :
    canonical (Binary.encode (rows c)) = true ∧
    card (Audit.Solutions h c) = multiplicity (Binary.encode (rows c)) := by
  let t : Target := ⟨n,h,c,fun i => Classical.choose (b.2 i),
    fun i => b.1 (Classical.choose_spec (b.2 (c i))),
    fun i => Classical.choose_spec (b.2 i)⟩
  exact ⟨(canonical_iff _).mpr ⟨t,rfl⟩,(Audit.on_table h c b _ (Binary.parse_encode _)).eq⟩

theorem on_tables (r : Relation) {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (c : Fin n → Fin n) (d : Fin m → Fin m) (bc : Bij c) (bd : Bij d) :
    problem r (frame (Binary.encode (rows c)) (Binary.encode (rows d))) ↔
      r (card (Audit.Solutions hn c)) (card (Audit.Solutions hm d)) := by
  obtain ⟨x,hx⟩ := read hn c bc
  obtain ⟨y,hy⟩ := read hm d bd
  rw [on_words r x y,hx,hy]

theorem half_complete : CompleteFor (HalfTest Eq) EqualFibres := by
  rw [show HalfTest Eq = CEqP from funext (fun L => propext (ceqp_iff_half L).symm)]
  exact equal_fibres_complete

theorem majority_complete : CompleteFor (HalfTest (· > ·)) MoreSolutions := by
  rw [show HalfTest (· > ·) = PP from funext (fun L => propext (pp_iff_majority L).symm)]
  exact more_solutions_complete

-- The two raw words below represent a singleton and the table [2,0,1].
-- This checks order, ties and rejection of an invalid pair.
theorem examples :
    let a := [false]
    let b := [true,true,true,false,false,false,true,true,false]
    EqualFibres (frame b b) ∧ ¬ MoreSolutions (frame b b) ∧
    MoreSolutions (frame b a) ∧ ¬ MoreSolutions (frame a b) ∧
    ¬ EqualFibres (frame a b) ∧ ¬ EqualFibres (frame [] []) := by
  intro a b
  have x : canonical a = true := by decide +kernel +revert
  have y : canonical b = true := by decide +kernel +revert
  have small : multiplicity a = 1 := one_count
  have big : multiplicity b = 3 := Audit.example_three
  have bad : valid (frame [] []) ≠ true := by decide
  unfold EqualFibres MoreSolutions
  rw [on_words Eq y y,on_words _ y y,on_words _ y x,on_words _ x y,on_words Eq x y,
    small,big]
  exact ⟨rfl,by decide,by decide,by decide,by decide,reject bad _⟩

#print axioms on_tables
#print axioms half_complete
#print axioms majority_complete
#print axioms examples
end Count.Compare
