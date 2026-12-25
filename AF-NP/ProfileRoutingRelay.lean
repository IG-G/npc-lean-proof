import ProfileRoutingPaths

/-! The two relay parts, with three banks of strings. -/
namespace Count.Profile.Routing
open Completion

variable {C P L : Type}

abbrev Wide (C P : Type) := C ⊕ P × Bool
abbrev Bank (P : Type) := P ⊕ P ⊕ P
abbrev one (p : P) : Bank P := .inl p
abbrev two (p : P) : Bank P := .inr (.inl p)
abbrev three (p : P) : Bank P := .inr (.inr p)

def wideCover (m : Lift.Cover C) (l : Lift.Cover P) : Lift.Cover (Wide C P) :=
  GraphSAT.combine m (GraphSlots.cross l GraphSlots.bits)

def bankCover (l : Lift.Cover P) : Lift.Cover (Bank P) :=
  GraphSAT.combine l (GraphSAT.combine l l)

def enlarge (f : C → C ⊕ P) (u v : P → P) : Wide C P → Wide C P ⊕ Bank P
  | .inl i => Sum.map Sum.inl one (f i)
  | .inr (p,false) => .inr (two (u p))
  | .inr (p,true) => .inr (three (v p))

def entry (h : P → C) (u v w : P → P) : Bank P → Wide C P
  | .inl p => .inr (u p,false)
  | .inr (.inl p) => .inr (v p,true)
  | .inr (.inr p) => .inl (h (w p))

def relay (c : Core C P L) (a : Plan P) : Core (Wide C P) (Bank P) (L ⊕ Bool) where
  H := enlarge c.H id id
  J := enlarge c.J a.σ.f a.τ.f
  headH := entry c.headH id id a.w.f
  headJ := entry c.headJ (a.σ.f ∘ a.σ.f) (a.τ.f ∘ a.τ.f) a.w.f
  part := Sum.map c.part Prod.snd

private theorem enlarge_inj {f : C → C ⊕ P} {h : P → C}
    {u v s t w : P → P} (inj : Function.Injective (close f h))
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hw : Function.Injective w) :
    Function.Injective (close (enlarge f u v) (entry h s t w)) := by
  have fi : Function.Injective f := fun {i j} e =>
    Sum.inl.inj (inj (a₁ := .inl i) (a₂ := .inl j) e)
  have hi : Function.Injective h := fun {i j} e =>
    Sum.inr.inj (inj (a₁ := .inr i) (a₂ := .inr j) (congrArg Sum.inl e))
  have apart (i p) : f i ≠ .inl (h (w p)) := by
    intro e
    cases inj (a₁ := .inl i) (a₂ := .inr (w p)) e
  rintro ((i | ⟨i,_|_⟩) | i | i | i) ((j | ⟨j,_|_⟩) | j | j | j) <;>
    simp only [close, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, enlarge, entry,
      two,three,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,hu.eq_iff,hv.eq_iff,hs.eq_iff,
      ht.eq_iff,hw.eq_iff,hi.eq_iff, and_true] <;> try simp
  all_goals try cases ei : f i
  all_goals try cases ej : f j
  all_goals simp [one]
  all_goals first
    | exact fun e => fi (ei.trans ((congrArg _ e).trans ej.symm))
    | exact fun e => apart i j (ei.trans (congrArg _ e))
    | exact fun e => apart j i (ej.trans (congrArg _ e.symm))

theorem enlarge_walk {f : C → C ⊕ P} {u v : P → P} {i p}
    (h : Walk f i p) : Walk (enlarge f u v) (.inl i) (one p) := by
  induction h with
  | stop e => exact .stop (by simp [enlarge,e])
  | step e _ ih => exact .step (by simp [enlarge,e]) ih

theorem enlarge_alt {c : Core C P L} {a : Plan P} {i p}
    (h : Walk c.alt i p) :
    Walk (relay c a).alt (.inl i.1,i.2) (one p.1,p.2) := by
  have eq (z : C × Bool) : (relay c a).alt (.inl z.1,z.2) =
      Sum.map (fun k => (.inl k.1,k.2)) (fun k => (one k.1,k.2)) (c.alt z) := by
    rcases z with ⟨z,_|_⟩
    · cases e : c.H z <;> simp [Core.alt,relay,enlarge,e]
    · cases e : c.J z <;> simp [Core.alt,relay,enlarge,e]
  induction h with
  | stop e => exact .stop (by rw [eq,e]; rfl)
  | step e _ ih => exact .step (by rw [eq,e]; rfl) ih

theorem Good.relay_good {c : Core C P L} (ok : Good c) (a : Plan P) :
    Good (relay c a) where
  hinj := enlarge_inj ok.hinj Function.injective_id Function.injective_id
    Function.injective_id Function.injective_id a.w.inj
  jinj := enlarge_inj ok.jinj a.σ.inj a.τ.inj
    (a.σ.inj.comp a.σ.inj) (a.τ.inj.comp a.τ.inj) a.w.inj
  out := by
    rintro (i | ⟨p,_|_⟩)
    · obtain ⟨q,h⟩ := ok.out i
      exact ⟨_,enlarge_walk h⟩
    · exact ⟨_,.stop rfl⟩
    · exact ⟨_,.stop rfl⟩
  alt := by
    rintro ⟨i | ⟨p,b⟩,j⟩
    · obtain ⟨q,h⟩ := ok.alt (i,j)
      exact ⟨_,enlarge_alt h⟩
    · cases b <;> cases j <;> exact ⟨_,.stop rfl⟩

#print axioms Good.relay_good
end Count.Profile.Routing
