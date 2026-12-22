import BilinearSites

/-!
The auxiliary permutation and the original fibre determine each other.
Equality of the two arc sums detects complete coverage of the phase walk.
-/
namespace Bilinear

variable {A : Type} {s t : I → I} {d e : Vec}
    {C X T : Lift.Perm A} {m : I → A}

/-- The adjacent-pair target is an involution on every point. -/
theorem Target.square (tar : Target C.f m) (x : A) : C.f (C.f x) = x := by
  by_cases h : ∃ i, x = m i
  · obtain ⟨i,rfl⟩ := h
    rw [tar.swap, tar.swap, mate_mate]
  · have eq := tar.fix x (fun i hi => h ⟨i,hi⟩)
    rw [eq,eq]

theorem covered_aux (tar : Target C.f m) (cov : Covered X.f m)
    (hx : phys C.f T.f = X.f) : Covered T.f m := by
  let P (x : A) := ∃ i j, iter T.f j (m i) = x
  have tm (i : I) : P (m i) := ⟨i,0,rfl⟩
  have tc (x : A) (h : P x) : P (C.f x) := by
    by_cases pct : ∃ i, x = m i
    · obtain ⟨i,rfl⟩ := pct
      rw [tar.swap]
      exact tm _
    · rwa [tar.fix x fun i hi => pct ⟨i,hi⟩]
  have tt (x : A) (h : P x) : P (T.f x) := by
    obtain ⟨i,j,rfl⟩ := h
    exact ⟨i,j+1,rfl⟩
  intro x
  obtain ⟨i,j,rfl⟩ := cov x
  induction j with
  | zero => exact tm i
  | succ j ih =>
    rw [iter, ← congrFun hx]
    exact tt _ (tc _ (tt _ (tt _ (tc _ ih))))

theorem aux_eq (tar : Target C.f m) (R : Lift.Perm A) (h : T.f = R.g ∘ C.f) :
    (∀ x, C.f x = R.f (R.f (X.f (R.f x)))) ↔ phys C.f T.f = X.f := by
  constructor
  · intro hs
    funext x
    simp only [phys,h,Function.comp_apply,tar.square,hs (R.g x),R.right,R.left]
  · intro hx x
    rw [← hx]
    simp only [phys,h,Function.comp_apply,tar.square,R.left,R.right]

def auxIso (tar : Target C.f m) (X : Lift.Perm A) :
    Count.Iso {T : Lift.Perm A // phys C.f T.f = X.f} (Lift.Solutions C.f X.f) where
  toFun T := ⟨C.comp T.val.inv, (aux_eq tar _ (T := T.val) (by
    funext x
    simp only [Lift.Perm.comp,Lift.Perm.inv,Function.comp_apply,C.left])).mpr T.property⟩
  invFun R := ⟨R.val.inv.comp C, (aux_eq tar R.val rfl).mp R.property⟩
  left T := by
    apply Subtype.ext
    apply Lift.Perm.ext
    intro x
    simp only [Lift.Perm.comp,Lift.Perm.inv,C.left]
  right R := by
    apply Subtype.ext
    apply Lift.Perm.ext
    intro x
    simp only [Lift.Perm.comp,Lift.Perm.inv,C.right]

theorem aux_toFun (tar : Target C.f m) (X : Lift.Perm A)
    (u : {T : Lift.Perm A // phys C.f T.f = X.f}) :
    u.val.f = ((auxIso tar X).toFun u).val.g ∘ C.f := by
  funext x
  change u.val.f x = u.val.f (C.g (C.f x))
  rw [C.left]

theorem hits_aux (l : Lift.Cover A) (tar : Target C.f m) (cov : Covered X.f m)
    (hx : phys C.f T.f = X.f) : Hits T.f m :=
  hits_of_covered l T.inj (covered_aux tar cov hx)

variable {f g : A → A}

theorem Arcs.size (h : Arcs f m s d) (hf : Function.Injective f)
    (hm : Function.Injective m) (cov : Covered f m) :
    Count.Size A (List.ofFn d).sum :=
  Count.Size.congr ⟨Sites.cover d, Sites.length d⟩ (h.coords hf hm cov)

theorem sums_eq (h : Arcs f m s d) (h' : Arcs g m t e) (hf : Function.Injective f)
    (hg : Function.Injective g) (hm : Function.Injective m)
    (cov : Covered f m) (cov' : Covered g m) :
    (List.ofFn d).sum = (List.ofFn e).sum :=
  (h.size hf hm cov).eq.symm.trans (h'.size hg hm cov').eq

/-- Distinct sites of the second diagram already saturate the finite space
if they have the same total length as the first, covering diagram. -/
theorem covered_of_sums (h : Arcs f m s d) (h' : Arcs g m t e)
    (hf : Function.Injective f) (hg : Function.Injective g) (hm : Function.Injective m)
    (cov : Covered f m) (heq : (List.ofFn d).sum = (List.ofFn e).sum) :
    Covered g m := by
  obtain ⟨l,hl⟩ := h.size hf hm cov
  let visit (z : Sites e) := iter g z.snd.val (m z.fst)
  have inj : Function.Injective visit := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    obtain ⟨rfl, huv⟩ := h'.distinct hg hm u.isLt v.isLt eq
    rw [Fin.ext huv]
  let xs := (Sites.cover e).xs.map visit
  have nd : xs.Nodup :=
    List.Pairwise.map visit (fun _ _ ne eq => ne (inj eq)) (Sites.cover e).nodup
  have sz : xs.length = l.xs.length := by
    rw [hl,heq, ← Sites.length]
    exact List.length_map _
  intro x
  by_cases hit : x ∈ xs
  · obtain ⟨z,_,eq⟩ := List.mem_map.mp hit
    exact ⟨z.fst,z.snd.val,eq⟩
  · have ext := List.nodup_cons.mpr ⟨hit,nd⟩
    have le := ext.length_le_of_subset (show x :: xs ⊆ l.xs from fun {_} _ => l.all _)
    rw [List.length_cons,sz] at le
    omega

#print axioms auxIso
#print axioms hits_aux
#print axioms sums_eq
#print axioms covered_of_sums

end Bilinear
