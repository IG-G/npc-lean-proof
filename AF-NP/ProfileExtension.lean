import ProfileRoutingCut
import ProfileWord

/-! Accounting for the two auxiliary permutations and all singleton
sites. These contributions are fixed, including for an empty fibre. -/
namespace Count.Profile.Routing
open Lift
variable {A B C P : Type}

private def sumInv (x : Perm A) (y : Perm B) :
    Iso (Inv (cube (onSum x y).f)) (Inv (cube x.f) × Inv (cube y.f)) where
  toFun u := (⟨fun i => u.val (.inl i), fun i => u.property (.inl i)⟩,
              ⟨fun i => u.val (.inr i), fun i => u.property (.inr i)⟩)
  invFun v := ⟨Sum.elim v.1.val v.2.val,by
    rintro (i|i)
    · exact v.1.property i
    · exact v.2.property i⟩
  left u := by apply Subtype.ext; funext i; cases i <;> rfl
  right _ := rfl

private def actionInv (a : Plan P) :
    Iso (Inv (cube (actions a).f)) (Inv (cube a.σ.f) × Inv (cube a.τ.f)) where
  toFun u := (⟨fun i => u.val (i,false), fun i => u.property (i,false)⟩,
              ⟨fun i => u.val (i,true), fun i => u.property (i,true)⟩)
  invFun v := ⟨fun w => if w.2 then v.2.val w.1 else v.1.val w.1,by
    rintro ⟨i,_|_⟩
    · exact v.1.property i
    · exact v.2.property i⟩
  left u := by apply Subtype.ext; funext ⟨i,j⟩; cases j <;> rfl
  right _ := rfl

noncomputable def overhead (l : Cover P) (a : Plan P) (len : Bank P → Nat) :=
  (stringCover (bankCover l) len).xs.length + Completion.cycles (cube a.σ.f) l.xs +
    Completion.cycles (cube a.τ.f) l.xs

theorem extended_cost (l : Cover P) (a : Plan P) (len : Bank P → Nat)
    (x : Perm C) {n : Nat} (h : Cost (Inv (cube x.f)) n) :
    Cost (Inv (cube (extend a len x).f)) (overhead l a len + n) := by
  have aux (w : Perm P) : Cost (Inv (cube w.f)) (Completion.cycles (cube w.f) l.xs) :=
    inv_size l _ (w.inj.comp (w.inj.comp w.inj))
  let s := stringCover (bankCover l) len
  have add := ((aux a.σ).prod (aux a.τ)).congr (actionInv a).symm
  have ext := (h.prod add).congr (sumInv x (actions a)).symm
  have fix : Cost (Inv (cube (still (StringSite len)).f)) s.xs.length :=
    Route.identity_cost ⟨s,rfl⟩
  have done := (ext.prod fix).congr (sumInv (onSum x (actions a)) (still _)).symm
  unfold overhead
  rwa [show (stringCover (bankCover l) len).xs.length + Completion.cycles (cube a.σ.f) l.xs +
      Completion.cycles (cube a.τ.f) l.xs + n =
      n + (Completion.cycles (cube a.σ.f) l.xs + Completion.cycles (cube a.τ.f) l.xs) +
      s.xs.length by unfold s; omega]

#print axioms extended_cost
end Count.Profile.Routing
