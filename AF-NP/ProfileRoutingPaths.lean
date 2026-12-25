import ProfileRoutingBase

/-! A finite open table with distinct predecessors and no internal cycle
induces a permutation between its entrances and exits. -/
namespace Count.Profile.Routing
open Completion

variable {C P L : Type}

private inductive Origin (f : C → C ⊕ P) (h : P → C) (a : P) : C ⊕ P → Prop where
  | start : Origin f h a (.inl (h a))
  | next {i} : Origin f h a (.inl i) → Origin f h a (f i)

variable {f : C → C ⊕ P} {h : P → C}

private theorem Origin.unique (inj : Function.Injective (close f h)) {a b : P} {i}
    (u : Origin f h a i) (v : Origin f h b i) : a = b := by
  induction u with
  | start =>
    generalize eq : Sum.inl (β := P) (h a) = x at v
    cases v with
    | start => exact Sum.inr.inj (inj (a₁ := .inr a) (a₂ := .inr b) eq)
    | @next j _ => cases inj (a₁ := .inr a) (a₂ := .inl j) eq
  | @next i _ ih =>
    generalize eq : f i = x at v
    cases v with
    | start => cases inj (a₁ := .inl i) (a₂ := .inr b) eq
    | @next j v =>
      cases Sum.inl.inj (inj (a₁ := .inl i) (a₂ := .inl j) eq)
      exact ih v

private theorem Walk.origin {a b : P} {i}
    (w : Walk f i b) (u : Origin f h a (.inl i)) : Origin f h a (.inr b) := by
  induction w with
  | stop eq => exact eq ▸ u.next
  | step eq _ ih => exact ih (eq ▸ u.next)

theorem path_exists (l : Lift.Cover P) (inj : Function.Injective (close f h))
    (out : ∀ i, ∃ p, Walk f i p) :
    ∃ r : Lift.Perm P, ∀ p, Walk f (h p) (r.f p) := by
  let r (a : P) := Classical.choose (out (h a))
  have w (a : P) : Walk f (h a) (r a) := Classical.choose_spec (out (h a))
  have distinct : Function.Injective r := by
    intro a b eq
    have ua : Origin f h a (.inr (r b)) := eq ▸ (w a).origin .start
    exact ua.unique inj ((w b).origin .start)
  exact ⟨GraphSlots.asPerm r ⟨distinct,onto l.xs l.all distinct⟩,w⟩

private def packed : (C × Bool ⊕ P × Bool) → (C ⊕ P) × Bool
  | .inl (i,b) => (.inl i,b)
  | .inr (p,b) => (.inr p,b)

private def tagged : (C × Bool ⊕ P × Bool) → (C ⊕ P) × Bool
  | .inl (i,b) => (.inl i,!b)
  | .inr (p,b) => (.inr p,b)

private theorem packed_inj :
    Function.Injective (@packed C P) := by
  rintro (⟨a,b⟩ | ⟨a,b⟩) (⟨i,j⟩ | ⟨i,j⟩) <;> simp [packed]

private theorem alt_tag (c : Core C P L) (u : C × Bool ⊕ P × Bool) :
    tagged (close c.alt c.headAlt u) =
      ((if (packed u).2 then close c.J c.headJ else close c.H c.headH) (packed u).1,
       (packed u).2) := by
  rcases u with ⟨i,b⟩ | ⟨p,b⟩
  · cases b
    · cases e : c.H i <;> simp [packed,tagged,close,Core.alt,e]
    · cases e : c.J i <;> simp [packed,tagged,close,Core.alt,e]
  · cases b <;> rfl

theorem Good.alt_inj {c : Core C P L} (ok : Good c) :
    Function.Injective (close c.alt c.headAlt) := by
  intro u v e
  have t := congrArg tagged e
  rw [alt_tag,alt_tag] at t
  obtain ⟨left,right⟩ := Prod.mk.inj t
  rw [right] at left
  apply packed_inj
  refine Prod.ext ?_ right
  split at left
  · exact ok.jinj left
  · exact ok.hinj left

/-- The first relay is a full cycle. The second realizes the desired
routing once the public return of the open table is accounted for. -/
structure Plan (P : Type) where
  σ : Lift.Perm P
  τ : Lift.Perm P
  w : Lift.Perm P

theorem plan_exists {c : Core C P L} (ok : Good c) (l : Lift.Cover P)
    (π : Lift.Perm P) :
    ∃ a : Plan P, Full a.σ.f ∧ (∀ p, Walk c.H (c.headH (a.w.f p)) (a.σ.f p)) ∧
      ∀ p, a.w.f (a.τ.f (a.σ.f p)) = π.f p := by
  obtain ⟨r,hr⟩ := path_exists l ok.hinj ok.out
  obtain ⟨s,hs,full,_⟩ := factor_even l.xs l.all Bijective.id rfl
  let σ := GraphSlots.asPerm s hs
  let w := r.inv.comp σ
  let τ := w.inv.comp (π.comp σ.inv)
  refine ⟨⟨σ,τ,w⟩,full,fun p => ?_,fun p => ?_⟩
  · change Walk c.H (c.headH (r.g (σ.f p))) (σ.f p)
    simpa using hr (r.g (σ.f p))
  · change w.f (w.g (π.f (σ.g (σ.f p)))) = π.f p
    simp

/-- The exit step counts once, so n is the number of core sites visited. -/
inductive Steps (f : C → C ⊕ P) : C → P → Nat → Prop where
  | stop {i p} : f i = .inr p → Steps f i p 1
  | step {i j p n} : f i = .inl j → Steps f j p n → Steps f i p (n+1)

def Core.xH (c : Core C P L) (x : Lift.Perm C) (i : C) : C ⊕ P :=
  Sum.map x.f id (c.H i)

theorem Steps.walk {i p n} (w : Steps f i p n) : Walk f i p := by
  induction w with
  | stop e => exact .stop e
  | step e _ ih => exact .step e ih

#print axioms path_exists
#print axioms Good.alt_inj
#print axioms plan_exists
end Count.Profile.Routing
