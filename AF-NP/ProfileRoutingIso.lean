import ProfileRoutingFull

/-! No freedom is introduced by either relay or by subdivision.
The two restrictions are proved independently. -/
namespace Count.Profile.Routing
open Lift

variable {C P L A B : Type}

def onSum (x : Perm A) (y : Perm B) : Perm (A ⊕ B) where
  f := Sum.map x.f y.f
  g := Sum.map x.g y.g
  left := by rintro (i | j) <;> simp
  right := by rintro (i | j) <;> simp

/-- A forced permutation on the entire second summand implies that
the first summand is preserved, including by the inverse. -/
private theorem restrictLeft (w : Perm (A ⊕ B)) (y : Perm B)
    (fixed : ∀ j, w.f (.inr j) = .inr (y.f j)) : ∃ x, onSum x y = w := by
  have act (i : A) : ∃ j, w.f (.inl i) = .inl j := by
    cases e : w.f (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      have h := fixed (y.g j)
      rw [y.right] at h
      cases w.inj (e.trans h.symm)
  have back (i : A) : ∃ j, w.g (.inl i) = .inl j := by
    cases e : w.g (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      have h := w.right (.inl i)
      rw [e,fixed] at h
      contradiction
  let f i := Classical.choose (act i)
  let g i := Classical.choose (back i)
  have hf i : w.f (.inl i) = .inl (f i) := Classical.choose_spec (act i)
  have hg i : w.g (.inl i) = .inl (g i) := Classical.choose_spec (back i)
  refine ⟨⟨f,g,?_,?_⟩,?_⟩
  · intro i
    have h := w.left (.inl i)
    rw [hf,hg] at h
    exact Sum.inl.inj h
  · intro i
    have h := w.right (.inl i)
    rw [hg,hf] at h
    exact Sum.inl.inj h
  · apply Perm.ext
    rintro (i | j)
    · exact (hf i).symm
    · exact (fixed j).symm

private noncomputable def sumIso {p : Perm A → Prop} {q : Perm (A ⊕ B) → Prop}
    (y : Perm B) (ok : ∀ x, q (onSum x y) ↔ p x)
    (fixed : ∀ w, q w → ∀ j, w.f (.inr j) = .inr (y.f j)) :
    Iso {x // p x} {w // q w} := by
  apply Iso.ofBijective (fun x => ⟨onSum x.val y,(ok _).mpr x.property⟩)
  constructor
  · intro x x' h
    apply Subtype.ext
    apply Perm.ext
    intro i
    exact Sum.inl.inj (β := B) (congrArg (fun w => w.val.f (.inl i)) h)
  · rintro ⟨w,hw⟩
    obtain ⟨x,rfl⟩ := restrictLeft w y (fixed w hw)
    exact ⟨⟨x,(ok _).mp hw⟩,rfl⟩

def actions (a : Plan P) : Perm (P × Bool) where
  f := fun | (p,false) => (a.σ.f p,false) | (p,true) => (a.τ.f p,true)
  g := fun | (p,false) => (a.σ.g p,false) | (p,true) => (a.τ.g p,true)
  left := by rintro ⟨i,_|_⟩ <;> simp
  right := by rintro ⟨i,_|_⟩ <;> simp

private theorem relayOld (c : Core C P L) (a : Plan P) (x : Perm C) (i : C) :
    let y := onSum x (actions a)
    Sum.map (y.f ∘ y.f) id ((relay c a).H (y.f (.inl i))) = (relay c a).J (.inl i) ↔
      Sum.map (x.f ∘ x.f) id (c.H (x.f i)) = c.J i := by
  cases h : c.H (x.f i) <;> cases j : c.J i <;>
    simp [relay,enlarge,onSum,h,j,one]

private theorem relayFits (c : Core C P L) (a : Plan P) (x : Perm C) :
    Fits (relay c a) (onSum x (actions a)) ↔ Fits c x := by
  constructor
  · rintro ⟨same,eq,heads⟩
    refine ⟨fun i => ?_,fun i => (relayOld c a x i).mp (eq (.inl i)),fun p => ?_⟩
    · exact Sum.inl.inj (β := Bool) (same (.inl i))
    · simpa [relay,onSum,three,entry] using heads (three (a.w.g p))
  · rintro ⟨same,eq,heads⟩
    refine ⟨?_,?_,?_⟩
    · rintro (i | ⟨p,_|_⟩)
      · exact congrArg Sum.inl (same i)
      · rfl
      · rfl
    · rintro (i | ⟨p,_|_⟩)
      · exact (relayOld c a x i).mpr (eq i)
      · rfl
      · rfl
    · rintro (p | p | p)
      · rfl
      · rfl
      · exact congrArg Sum.inl (heads _)

private theorem relayForce (c : Core C P L) (a : Plan P)
    (x : Perm (Wide C P)) (h : Fits (relay c a) x) (t : P × Bool) :
    x.f (.inr t) = .inr ((actions a).f t) := by
  have same := h.1 (.inr t)
  have eq := h.2.1 (.inr t)
  rcases t with ⟨p,_|_⟩ <;>
    cases e : x.f (.inr _) <;>
    simp [e,relay,actions] at same eq ⊢
  all_goals
    rename_i q
    rcases q with ⟨q,_|_⟩ <;> simp [enlarge,two,three] at same eq ⊢
    exact eq

noncomputable def relayIso (c : Core C P L) (a : Plan P) :
    Iso (Solutions c) (Solutions (relay c a)) :=
  sumIso (actions a) (relayFits c a) (relayForce c a)


def still (A : Type) : Perm A := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

private theorem threadOld (c : Core C P L) (len : P → Nat) (x : Perm C) (i : C) :
    let y := onSum x (still (StringSite len))
    c.thJ len (.inl i) = y.f (y.f (c.thH len (y.f (.inl i)))) ↔
      Sum.map (x.f ∘ x.f) id (c.H (x.f i)) = c.J i := by
  dsimp only [Core.thH,Core.thJ,onSum,Sum.map_inl,thread]
  rw [← (enter_inj (C := C) len).eq_iff (b := c.J i),eq_comm]
  cases e : c.H (x.f i) <;> rfl

variable (c : Core C P L) (len : P → Nat) (l : Cover (Domain C len))
  (H J : Perm (Domain C len))

def threadPart : Perm (Domain C len) → Prop := fun x =>
  (∀ i, GraphSlots.number l (c.label len) (x.f i) = GraphSlots.number l (c.label len) i) ∧
  (∀ i, J.f i = x.f (x.f (H.f (x.f i))))

private theorem threadFits (hh : H.f = c.thH len) (hj : J.f = c.thJ len) (x : Perm C) :
    threadPart c len l H J (onSum x (still (StringSite len))) ↔ Fits c x := by
  unfold threadPart
  simp only [GraphSlots.number_eq,hh,hj]
  constructor
  · rintro ⟨same,eq⟩
    refine ⟨fun i => ?_,fun i => (threadOld c len x i).mp (eq (.inl i)),fun p => ?_⟩
    · exact Sum.inl.inj (β := StringSite len) (same (.inl i))
    · have h := eq (.inr ⟨p,Fin.last (len p)⟩)
      simpa [Core.thJ,Core.thH,onSum,still,thread_last] using h.symm
  · rintro ⟨same,eq,heads⟩
    constructor
    · rintro (i | t)
      · exact congrArg Sum.inl (same i)
      · rfl
    · rintro (i | ⟨p,i⟩)
      · exact (threadOld c len x i).mpr (eq i)
      · simp only [Core.thH,Core.thJ,onSum,still,Sum.map_inr,id_eq,thread]
        split
        · rfl
        · exact congrArg Sum.inl (heads _).symm

private theorem threadForce (x : Perm (Domain C len)) (h : threadPart c len l H J x)
    (t : StringSite len) : x.f (.inr t) = .inr ((still _).f t) := by
  have same := (GraphSlots.number_eq _ _ _ _).mp (h.1 (.inr t))
  cases e : x.f (.inr t) <;> simp [e,Core.label,still] at same ⊢
  exact same

noncomputable def threadIso (hh : H.f = c.thH len) (hj : J.f = c.thJ len) :
    Iso (Solutions c) (Partitions H J (GraphSlots.number l (c.label len))) :=
  sumIso (still _) (threadFits c len l H J hh hj) (threadForce c len l H J)

#print axioms relayIso
#print axioms threadIso
end Count.Profile.Routing
