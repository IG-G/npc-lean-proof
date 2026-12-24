import CountBase

/-!
The correspondence with the one-level VMPC function of Zoltak (FSE 2004).
With the successor S(x) = x + 1 mod n, VMPC maps P to the permutation
Q[x] = P[P[P[x]] + 1], that is Q = P S P P in right-to-left composition.
The equation C = R R X R holds exactly when the inverse of C is the VMPC
value of the inverse of R. Taking inverses is a bijection between the two
solution sets, so fibre sizes agree, and image membership for VMPC is the
language `Reduction.Member` applied to the table of the inverse.
-/
namespace Lift

variable {n : Nat}

/-- Add one modulo n, the inverse of `physical`. -/
def succMod (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩

@[simp] theorem physical_succMod (i : Fin n) : physical (succMod i) = i := by
  apply Fin.ext; simp only [physical, succMod]; split <;> split <;> omega

@[simp] theorem succMod_physical (i : Fin n) : succMod (physical i) = i := by
  apply Fin.ext; simp only [physical, succMod]; split <;> split <;> omega

theorem succMod_val (i : Fin n) : (succMod i).val = (i.val + 1) % n := by
  simp only [succMod]
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · have e : i.val + 1 = n := by omega
    simp [e]

/-- The one-level VMPC function: Q[x] = P[P[P[x]] + 1]. -/
def vmpc (P : Perm (Fin n)) (x : Fin n) : Fin n := P.f (succMod (P.f (P.f x)))

/-- C = R R X R if and only if the inverse of C is VMPC of the inverse of R. -/
theorem vmpc_iff (C R : Perm (Fin n)) :
    (∀ a, C.f a = R.f (R.f (physical (R.f a)))) ↔ ∀ x, C.g x = vmpc R.inv x := by
  constructor
  · intro h x
    show C.g x = R.g (succMod (R.g (R.g x)))
    have e := h (R.g (succMod (R.g (R.g x))))
    simp only [Perm.right, physical_succMod] at e
    exact ((C.left _).symm.trans (congrArg C.g e)).symm
  · intro h a
    have e := h (R.f (R.f (physical (R.f a))))
    simp only [vmpc, Perm.inv, Perm.left, succMod_physical] at e
    exact (congrArg C.f e).symm.trans (C.right _)

/-- The VMPC preimages of a table Q. -/
def VmpcPreimages (Q : Fin n → Fin n) := {P : Perm (Fin n) // ∀ x, Q x = vmpc P x}

/-- Taking the inverse of R maps the solutions of C = R R X R onto the
VMPC preimages of the inverse of C. -/
def vmpcIso (C : Perm (Fin n)) :
    Count.Iso (Solutions C.f physical) (VmpcPreimages C.g) :=
  ⟨fun R => ⟨R.val.inv, (vmpc_iff C R.val).mp R.property⟩,
   fun P => ⟨P.val.inv, (vmpc_iff C P.val.inv).mpr P.property⟩,
   fun _ => rfl, fun _ => rfl⟩

/-- A table lies in the image of VMPC exactly when the table of its inverse
lies in the image of R ↦ R R X R. -/
theorem image_iff (Q : Perm (Fin n)) :
    (∃ P : Perm (Fin n), ∀ x, Q.f x = vmpc P x) ↔
      ∃ R : Perm (Fin n), ∀ a, Q.g a = R.f (R.f (physical (R.f a))) := by
  constructor
  · rintro ⟨P, h⟩
    exact ⟨P.inv, (vmpc_iff Q.inv P.inv).mpr h⟩
  · rintro ⟨R, h⟩
    exact ⟨R.inv, (vmpc_iff Q.inv R).mp h⟩

/-- Image membership for VMPC is the language of the decision problem,
applied to the list of values of the inverse table. -/
theorem image_member (pos : 0 < n) (Q : Perm (Fin n)) :
    (∃ P : Perm (Fin n), ∀ x, Q.f x = vmpc P x) ↔
      Reduction.Member (List.ofFn (fun i => (Q.g i).val)) := by
  rw [image_iff]
  constructor
  · rintro ⟨R, h⟩
    exact ⟨n, pos, R, congrArg _ (funext fun i => by rw [h])⟩
  · rintro ⟨m, _, R, e⟩
    have len := congrArg List.length e
    simp only [List.length_ofFn] at len
    subst len
    refine ⟨R, fun a => Fin.ext ?_⟩
    have := congrArg (fun l => l[a.val]?) e
    simpa using this

#print axioms physical_succMod
#print axioms succMod_val
#print axioms vmpc_iff
#print axioms vmpcIso
#print axioms image_iff
#print axioms image_member

/-- Degree three: VMPC of the identity is the successor, Q[x] = x + 1. -/
example (x : Fin 3) :
    vmpc ⟨id, id, fun _ => rfl, fun _ => rfl⟩ x = succMod x := by
  decide +kernel +revert

end Lift
