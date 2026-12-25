import ProfileRealization

/-! Audit the statement using ordinary bijective functions on Fin n,
the predecessor modulo n, and an equality of naturals without truncating
subtraction or division. A given R can occur only once. -/
namespace Count.Profile.Plain
open TreeTime.DefinitionAudit

abbrev Exact {n : Nat} (hn : 0 < n) (c : Fin n → Fin n) (j : Nat) :=
  {r : Fin n → Fin n // Bij r ∧
    (∀ i, c i = r (r (predMod hn (r i)))) ∧
    2*j + Completion.cycles c (List.ofFn id) +
      Completion.cycles (fun i => r (r (r i))) (List.ofFn id) = n+1}

theorem exact_size (t : Reduction.Target) (j : Nat) :
    Size (Exact t.positive t.table.f j) (coeff t j) := by
  have pred : @Lift.physical t.degree = predMod t.positive :=
    funext fun i => Fin.ext (Lift.physical_val i)
  let forget (x : Level t j) : Exact t.positive t.table.f j :=
    ⟨x.val.val.f,⟨x.val.val.inj,fun i => ⟨_,x.val.val.right i⟩⟩,
      by rw [← pred]; exact x.val.property, by
        have h := genus_exact t.positive t.table x.val
        rw [x.property] at h
        exact h⟩
  apply (coeff_size t j).congr
  apply Iso.ofBijective forget
  constructor
  · intro x y he
    exact Subtype.ext (Subtype.ext (Lift.Perm.ext (congrFun (congrArg Subtype.val he))))
  · rintro ⟨r,hb,he,hg⟩
    rw [← pred] at he
    let x : Fibre t := ⟨⟨r,fun i => Classical.choose (hb.2 i),
      fun i => hb.1 (Classical.choose_spec (hb.2 (r i))),
      fun i => Classical.choose_spec (hb.2 i)⟩,he⟩
    have d := genus_exact t.positive t.table x
    change 2*j + Completion.cycles t.table.f (Lift.Cover.fin _).xs +
      Completion.cycles (cube x.val.f) (Lift.Cover.fin _).xs = _ at hg
    exact ⟨⟨x,by omega⟩,rfl⟩

theorem realization (Q : List Nat) :
    ∃ (n : Nat) (hn : 0 < n) (c : Fin n → Fin n) (A B : Nat),
      Bij c ∧ 0 < A ∧ ∀ j, Size (Exact hn c j)
        (if j < B then 0 else A * (Q[j-B]?).getD 0) := by
  obtain ⟨t,A,B,hA,h⟩ := Profile.realization Q
  refine ⟨_,t.positive,t.table.f,A,B,⟨t.table.inj,fun j => ⟨_,t.table.right j⟩⟩,hA,fun j => ?_⟩
  rw [← h]
  exact exact_size t j

#print axioms exact_size
#print axioms realization
end Count.Profile.Plain
