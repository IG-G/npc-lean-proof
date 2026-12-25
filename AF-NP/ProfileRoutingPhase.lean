import ProfileRoutingIso
import ProfileRoute

/-! Any collection of terminating paths admits a phase description using only
the values at the entrances. The actual steps through each path count modulo three. -/
namespace Count.Profile.Routing

variable {C P L : Type}

theorem Steps.unique {f : C → C ⊕ P} {i p q n m}
    (a : Steps f i p n) (b : Steps f i q m) : p = q ∧ n = m := by
  induction a generalizing m with
  | stop e =>
    cases b with
    | stop h => exact ⟨Sum.inr.inj (e.symm.trans h),rfl⟩
    | step h _ => rw [e] at h; contradiction
  | step e _ ih =>
    cases b with
    | stop h => rw [e] at h; contradiction
    | step h w =>
      cases Sum.inl.inj (e.symm.trans h)
      obtain ⟨rfl,rfl⟩ := ih w
      exact ⟨rfl,rfl⟩

theorem Walk.steps {f : C → C ⊕ P} {i p} (a : Walk f i p) : ∃ n, Steps f i p n := by
  induction a with
  | stop e => exact ⟨1,.stop e⟩
  | step e _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,.step e h⟩

theorem mod_add (n m : Nat) :
    Fin.ofNat 3 (n+m) = Fin.ofNat 3 n + Fin.ofNat 3 m := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_ofNat]
  omega

private theorem inc (j : Fin 3) (n : Nat) :
    j + Fin.ofNat 3 n + 1 = j + Fin.ofNat 3 (n+1) := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_ofNat]
  omega

private theorem dec (j : Fin 3) (n : Nat) :
    j + 1 - Fin.ofNat 3 (n+1) = j - Fin.ofNat 3 n := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_sub,Fin.val_ofNat]
  omega

private theorem cancel : ∀ i j : Fin 3, i - j + j = i := by decide

variable {f : C → C ⊕ P} {head : P → C} {g : C → C}

private theorem Steps.phase {i p n} (w : Steps f i p n)
    (link : ∀ i, g i = Sum.elim id head (f i)) (u : Phase g) (j : Fin 3) :
    u.val (head p) j = u.val i (j + Fin.ofNat 3 n) := by
  induction w with
  | @stop i p eq =>
    have e : g i = head p := by rw [link,eq]; rfl
    exact e ▸ u.property i j
  | @step i k p n eq _ ih =>
    have e : g i = k := by rw [link,eq]; rfl
    rw [ih,← e,u.property,inc]

private theorem backwards (out : ∀ i, ∃ p, Walk f i p) (v : P → Fin 3 → Bool) :
    ∃ u : C → Fin 3 → Bool, ∀ {i p n}, Steps f i p n →
      ∀ j, u i j = v p (j - Fin.ofNat 3 n) := by
  have term (i : C) : ∃ t : P × Nat, Steps f i t.1 t.2 := by
    obtain ⟨p,h⟩ := out i
    obtain ⟨n,w⟩ := h.steps
    exact ⟨(p,n),w⟩
  let t (i : C) := Classical.choose (term i)
  have path i : Steps f i (t i).1 (t i).2 := Classical.choose_spec (term i)
  refine ⟨fun i j => v (t i).1 (j - Fin.ofNat 3 (t i).2),?_⟩
  intro i p n h j
  obtain ⟨rfl,rfl⟩ := (path i).unique h
  rfl

noncomputable def phaseIsoOfPaths
    (link : ∀ i, g i = Sum.elim id head (f i)) (out : ∀ i, ∃ p, Walk f i p)
    (r : Route P) (track : P → P)
    (paths : ∀ p, ∃ n, Steps f (head p) (r.link.f (track p)) n ∧ Fin.ofNat 3 n = r.res p) :
    Iso (Phase g) (r.States track) := by
  let view (u : Phase g) : r.States track :=
    ⟨fun p => u.val (head p),by
      intro p j
      obtain ⟨n,w,e⟩ := paths p
      rw [← e]
      exact w.phase link u j⟩
  apply Iso.ofBijective view
  constructor
  · intro u v e
    apply Subtype.ext
    funext i j
    obtain ⟨p,h⟩ := out i
    obtain ⟨n,w⟩ := h.steps
    have d := congrArg (fun x : r.States track => x.val p (j - Fin.ofNat 3 n)) e
    change u.val (head p) _ = v.val (head p) _ at d
    rwa [w.phase link,w.phase link,cancel] at d
  · intro v
    obtain ⟨u,hu⟩ := backwards out v.val
    have heads (p : P) (j : Fin 3) : u (head p) j = v.val p j := by
      obtain ⟨n,w,e⟩ := paths p
      rw [hu w,e,v.property,cancel]
    refine ⟨⟨u,?_⟩,Subtype.ext (funext fun p => funext (heads p))⟩
    intro i j
    rw [link]
    cases e : f i with
    | inr p =>
      change u (head p) j = _
      rw [heads,hu (.stop e)]
      exact congrArg (v.val p) (show j = j + 1 - Fin.ofNat 3 1 by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_sub,Fin.val_ofNat]
        omega)
    | inl k =>
      obtain ⟨p,h⟩ := out k
      obtain ⟨n,w⟩ := h.steps
      change u k j = _
      rw [hu w,hu (.step e w),dec]

#print axioms phaseIsoOfPaths
end Count.Profile.Routing
