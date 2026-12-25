import ProfileAudit

/-! Count cycles of a permutation of a finite set by the independent
Boolean choices on its orbits. The basis for the count is Completion.cycles. -/
namespace Count.Profile
open Completion
variable {A B : Type}

abbrev Inv (f : A → A) := {u : A → Bool // ∀ i, u (f i) = u i}

def cube (f : A → A) (i : A) := f (f (f i))

abbrev Phase (f : A → A) :=
  {u : A → Fin 3 → Bool // ∀ i j, u (f i) j = u i (j + 1)}

def phaseIso (f : A → A) : Iso (Inv (cube f)) (Phase f) where
  toFun u := ⟨fun i j => if j = 0 then u.val i else
        if j = 1 then u.val (f i) else u.val (f (f i)), by
    intro i j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h <;> subst j
    · rfl
    · rfl
    · exact u.property i⟩
  invFun v := ⟨fun i => v.val i 0, fun i => by
    change v.val (f (f (f i))) 0 = v.val i 0
    rw [v.property,v.property,v.property]
    rfl⟩
  left _ := rfl
  right v := by
    apply Subtype.ext
    funext i j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h <;> subst j
    · rfl
    · exact v.property i 0
    · exact (v.property (f i) 0).trans (v.property i 1)


private theorem basis (f : A → A) (xs : List A) :
    ∃ ys : List A, ys.length = Completion.cycles f xs ∧
      ys.Pairwise (fun i j => ¬ Reach f i j) ∧ (∀ i ∈ ys, i ∈ xs) ∧
      ∀ i ∈ xs, Hits f i ys := by
  classical
  induction xs with
  | nil => exact ⟨[],rfl,.nil,by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,len,pw,sub,hit⟩ := ih
    rw [Completion.cycles]
    split
    · rename_i h
      refine ⟨ys,len,pw,fun i hi => List.mem_cons_of_mem _ (sub i hi),?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨b,hb,r⟩ := h
        obtain ⟨d,hd,s⟩ := hit b hb
        exact ⟨d,hd,r.trans s⟩
      exact hit i hi
    · rename_i h
      refine ⟨a :: ys,by simp [len],List.pairwise_cons.mpr ⟨?_,pw⟩,?_,?_⟩
      · exact fun i hi e => h ⟨i,sub i hi,e⟩
      · simp only [List.mem_cons, or_imp, forall_and, forall_eq]
        exact ⟨.inl trivial, fun i h => .inr (sub i h)⟩
      · intro i hi
        rw [hits_cons]
        rcases List.mem_cons.mp hi with rfl | hi
        · exact .inl .refl
        exact .inr (hit i hi)

theorem inv_size (l : Lift.Cover A) (f : A → A) (inj : Function.Injective f) :
    Size (Inv f) (2^Completion.cycles f l.xs) := by
  classical
  obtain ⟨ys,len,pw,_,hit⟩ := basis f l.xs
  have ex (i : A) : ∃ j, Reach f i (ys.get j) := by
    obtain ⟨b,hb,r⟩ := hit i (l.all i)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨j,r⟩
  let k := fun i => Classical.choose (ex i)
  have spec (i : A) : Reach f i (ys.get (k i)) := Classical.choose_spec (ex i)
  have unique (i j : Fin ys.length) (h : Reach f (ys.get i) (ys.get j)) : i = j := by
    have nd := List.pairwise_iff_getElem.mp pw
    apply Fin.ext
    have a : ¬ i.val < j.val := fun lt => nd _ _ i.isLt j.isLt lt h
    have b : ¬ j.val < i.val := fun lt =>
      nd _ _ j.isLt i.isLt lt (h.symm l.xs l.all inj)
    omega
  have same (i : A) : k (f i) = k i :=
    unique _ _ (((Reach.step .refl).trans (spec (f i))).symm l.xs l.all inj |>.trans (spec i))
  have fixed (u : Inv f) (i j : A) (r : Reach f i j) : u.val j = u.val i := by
    induction r with
    | refl => rfl
    | step _ ih => exact (u.property _).trans ih
  rw [← len]
  exact ((size_fin ys.length).arr (show Size Bool 2 from ⟨GraphSlots.bits,rfl⟩)).congr
    ⟨fun v => ⟨fun i => v (k i),fun i => congrArg v (same i)⟩,
     fun u j => u.val (ys.get j), fun v => funext (fun j => congrArg v (unique _ _
       ((spec (ys.get j)).symm l.xs l.all inj))), fun u => Subtype.ext (funext fun i =>
       fixed u i _ (spec i))⟩

theorem count_of_size (l : Lift.Cover A) (f : A → A) (inj : Function.Injective f)
    {n : Nat} (h : Size (Inv f) (2^n)) : Completion.cycles f l.xs = n :=
  (Nat.pow_right_inj (by decide : 1 < 2)).mp ((inv_size l f inj).eq.symm.trans h.eq)

#print axioms inv_size
#print axioms count_of_size
end Count.Profile
