import BilinearProfiles
import BilinearSupport

/-! The support test for adjoining a fifth coefficient, Section 120.
This is a restriction on physical solutions for arbitrary targets. -/
namespace Bilinear
open Count Count.Profile

variable {n : Nat} {C : Lift.Perm (Fin n)} {i j : Nat}

private theorem present (h : 0 < coefficient C i j) : Nonempty (Level C i j) := by
  apply Classical.byContradiction
  intro no
  have empty : Size (Level C i j) 0 :=
    ⟨⟨[],by simp,fun x => (no ⟨x⟩).elim⟩,rfl⟩
  exact Nat.ne_of_gt h empty.eq

/-- r is the number of cycles of the contributing permutation. -/
theorem numerical_support (hn : 0 < n) (h : 0 < coefficient C i j) :
    ∃ r : Nat, 0 < r ∧ j ≤ r ∧
      Completion.cycles C.f (Lift.Cover.fin n).xs + 2*(i+j) + r = n+1 ∧
      (r = j → n%3 = 0) ∧ (r = j+1 → n%3 ≠ 0) := by
  obtain ⟨R,hw⟩ := present h
  let l := Lift.Cover.fin n
  have len : l.xs.length = n := List.length_ofFn
  have pos := Completion.cycles_pos R.val.f l.xs (by intro eq; rw [eq] at len; simp at len; omega)
  have gen := genus_exact hn C R
  change (genus C R.val, thirds l R.val) = (i,j) at hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
  rw [cube_split] at gen
  refine ⟨_,pos,thirds_le l R.val,?_,?_,?_⟩
  · dsimp only [l]; omega
  · intro eq
    exact len ▸ all_divisible l R.val eq.symm
  · intro eq
    exact len ▸ one_exception l R.val eq.symm

/-- At defect four, a mixed term forces the degree residue and
automatically rules out all terms outside the bilinear square. -/
theorem support_four (hn : 0 < n)
    (defect : Completion.cycles C.f (Lift.Cover.fin n).xs + 4 = n)
    (mix : 0 < coefficient C 1 1) :
    n%3 = 0 ∧ ∀ g t, 0 < coefficient C g t → g ≤ 1 ∧ t ≤ 1 := by
  obtain ⟨r,a,b,c,d,_⟩ := numerical_support hn mix
  have res := d (by omega)
  refine ⟨res,?_⟩
  intro g t hit
  obtain ⟨s,e,f,k,_,l⟩ := numerical_support hn hit
  omega

/-- At defect five a mixed term precludes a second divisible cycle.
The only new possible position is the pure genus-two term. -/
theorem support_five (hn : 0 < n)
    (defect : Completion.cycles C.f (Lift.Cover.fin n).xs + 5 = n)
    (mix : 0 < coefficient C 1 1) :
    n%3 ≠ 0 ∧ ∀ g t, 0 < coefficient C g t → g+t ≤ 2 ∧ t ≤ 1 := by
  obtain ⟨r,a,b,c,_,d⟩ := numerical_support hn mix
  have res := d (by omega)
  refine ⟨res,?_⟩
  intro g t hit
  obtain ⟨s,e,f,k,l,_⟩ := numerical_support hn hit
  omega

theorem mixed_bounds (hn : 0 < n) (mix : 0 < coefficient C 1 1) :
    (0 < coefficient C 2 0 → Completion.cycles C.f (Lift.Cover.fin n).xs + 5 ≤ n) ∧
    (0 < coefficient C 0 2 → Completion.cycles C.f (Lift.Cover.fin n).xs + 6 ≤ n) := by
  obtain ⟨r,a,_,c,_,_⟩ := numerical_support hn mix
  by_cases f : Completion.cycles C.f (Lift.Cover.fin n).xs + 4 = n
  · have all := (support_four hn f mix).2
    exact ⟨fun h => by have := all 2 0 h; omega, fun h => by have := all 0 2 h; omega⟩
  refine ⟨fun _ => by omega,fun h => ?_⟩
  by_cases e : Completion.cycles C.f (Lift.Cover.fin n).xs + 5 = n
  · have := (support_five hn e mix).2 0 2 h
    omega
  omega

/-- Checking exactly five positions suffices under the two hypotheses. -/
theorem five_coefficients (hn : 0 < n)
    (defect : Completion.cycles C.f (Lift.Cover.fin n).xs + 5 = n)
    (mix : 0 < coefficient C 1 1) (g t : Nat) :
    coefficient C g t =
      value (coefficient C 0 0) (coefficient C 1 0) (coefficient C 0 1)
        (coefficient C 1 1) g t + (if (2,0) = (g,t) then coefficient C 2 0 else 0) := by
  by_cases small : g+t ≤ 2 ∧ t ≤ 1
  · have cases5 : (g = 0 ∧ t = 0) ∨ (g = 1 ∧ t = 0) ∨ (g = 0 ∧ t = 1) ∨
        (g = 1 ∧ t = 1) ∨ (g = 2 ∧ t = 0) := by omega
    rcases cases5 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp [value]
  have zero : coefficient C g t = 0 := by
    have := (support_five hn defect mix).2 g t
    omega
  have neq (u v : Nat) (lt : u+v ≤ 2) (le : v ≤ 1) : (u,v) ≠ (g,t) := by
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact small ⟨lt,le⟩
  simp only [zero,value,ite_eq_right (neq 0 0 (by decide) (by decide)),
    ite_eq_right (neq 1 0 (by decide) (by decide)),ite_eq_right (neq 0 1 (by decide) (by decide)),
    ite_eq_right (neq 1 1 (by decide) (by decide)),ite_eq_right (neq 2 0 (by decide) (by decide)),
    Nat.add_zero]

#print axioms numerical_support
#print axioms support_four
#print axioms support_five
#print axioms mixed_bounds
#print axioms five_coefficients
end Bilinear
