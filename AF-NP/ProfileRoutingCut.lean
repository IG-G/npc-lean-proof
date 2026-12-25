import ProfileRoutingPhase

/-! Follow xH from one core entrance to the next, cutting exactly the last
arrow of each third string. The cut table also records every internal site. -/
namespace Count.Profile.Routing
open Lift

variable {C P L : Type}

def extend (a : Plan P) (len : Bank P → Nat) (x : Perm C) : Perm (Site C len) :=
  onSum (onSum x (actions a)) (still _)

def arrival (c : Core C P L) (x : Perm C) (len : Bank P → Nat) (p : P) : Site C len :=
  .inl (.inl (x.f (c.headH p)))

def after (a : Plan P) (len : Bank P → Nat) : Bank P → Site C len ⊕ P
  | .inl p => .inl (.inl (.inr (a.σ.f p,false)))
  | .inr (.inl p) => .inl (.inl (.inr (a.τ.f p,true)))
  | .inr (.inr p) => .inr (a.w.f p)

def cut (c : Core C P L) (a : Plan P) (len : Bank P → Nat) (x : Perm C) :
    Site C len → Site C len ⊕ P
  | .inl (.inl i) => .inl (Sum.elim (fun j => .inl (.inl j))
      (fun p => start len (one p)) (c.xH x i))
  | .inl (.inr (p,false)) => .inl (start len (two p))
  | .inl (.inr (p,true)) => .inl (start len (three p))
  | .inr ⟨b,i⟩ => if h : i.val < len b then
      .inl (.inr ⟨b,⟨i.val + 1,by omega⟩⟩) else after a len b

def duration (a : Plan P) (len : Bank P → Nat) (p : P) :=
  len (one p) + len (two (a.σ.f p)) + len (three (a.τ.f (a.σ.f p))) + 5

variable (c : Core C P L) (a : Plan P) (len : Bank P → Nat) (x : Perm C)

theorem cut_link (i : Site C len) :
    ((extend a len x).f ∘ (relay c a).thH len) i =
      Sum.elim id (arrival c x len) (cut c a len x i) := by
  rcases i with ((i | ⟨p,_|_⟩) | ⟨b,i⟩)
  · cases e : c.H i <;>
      simp [extend,onSum,still,Core.thH,relay,thread,enlarge,e,cut,Core.xH,start,enter]
  · rfl
  · rfl
  · simp only [Function.comp_apply,Core.thH,cut,thread]
    split
    · rfl
    · rcases b with p | p | p <;> rfl

private theorem to_end (b : Bank P) (p : P) (n : Nat)
    (tail : ∀ j, cut c a len x j = after a len b → Steps (cut c a len x) j p n)
    (i : Fin (len b+1)) :
    Steps (cut c a len x) (.inr ⟨b,i⟩) p (n + (len b - i.val)) := by
  by_cases lt : i.val < len b
  · have eq : n + (len b - i.val) = n + (len b - (i.val+1)) + 1 := by omega
    rw [eq]
    exact .step (by simp [cut,lt]) (to_end b p n tail ⟨i.val+1,by omega⟩)
  · rw [Nat.sub_eq_zero_of_le (by omega : len b ≤ i.val),Nat.add_zero]
    exact tail _ (by simp [cut,lt])
termination_by len b - i.val
decreasing_by omega

private theorem at_three (p : P) (i : Fin (len (three p) + 1)) :
    Steps (cut c a len x) (.inr ⟨three p,i⟩) (a.w.f p) (1 + (len (three p) - i.val)) :=
  to_end c a len x (three p) _ 1 (fun _ e => .stop e) i

private theorem at_two (p : P) (i : Fin (len (two p) + 1)) :
    Steps (cut c a len x) (.inr ⟨two p,i⟩) (a.w.f (a.τ.f p))
      (1 + len (three (a.τ.f p)) + 1 + 1 + (len (two p) - i.val)) := by
  have t := at_three c a len x (a.τ.f p) 0
  simp only [Fin.val_zero,Nat.sub_zero] at t
  exact to_end c a len x (two p) _ _ (fun _ e => .step e (.step rfl t)) i

private theorem at_one (p : P) (i : Fin (len (one p) + 1)) :
    Steps (cut c a len x) (.inr ⟨one p,i⟩) (a.w.f (a.τ.f (a.σ.f p))) (duration a len p - i.val) := by
  have t := to_end c a len x (one p) _ _ (fun _ e =>
    Steps.step e (.step rfl (at_two c a len x (a.σ.f p) 0))) i
  simp only [Fin.val_zero,Nat.sub_zero] at t
  have eq : duration a len p - i.val =
      1 + len (three (a.τ.f (a.σ.f p))) + 1 + 1 + len (two (a.σ.f p)) + 1 + 1 +
        (len (one p) - i.val) := by unfold duration; omega
  rw [eq]
  exact t

theorem travel {i p n} (w : Steps (c.xH x) i p n) :
    Steps (cut c a len x) (.inl (.inl i)) (a.w.f (a.τ.f (a.σ.f p))) (n + duration a len p) := by
  induction w with
  | @stop i p eq =>
    have t := at_one c a len x p 0
    simp only [Fin.val_zero,Nat.sub_zero] at t
    rw [Nat.add_comm]
    exact .step (by simp [cut,eq,start]) t
  | step eq _ ih =>
    rw [Nat.succ_add]
    exact .step (by simp [cut,eq]) ih

theorem cut_out (out : ∀ i, ∃ p, Walk (c.xH x) i p) :
    ∀ i, ∃ p, Walk (cut c a len x) i p := by
  rintro ((i | ⟨p,_|_⟩) | ⟨p | p | p,i⟩)
  · obtain ⟨p,h⟩ := out i
    obtain ⟨n,w⟩ := h.steps
    exact ⟨_,(travel c a len x w).walk⟩
  · exact ⟨_,.step rfl (at_two c a len x p 0).walk⟩
  · exact ⟨_,.step rfl (at_three c a len x p 0).walk⟩
  · exact ⟨_,(at_one c a len x p i).walk⟩
  · exact ⟨_,(at_two c a len x p i).walk⟩
  · exact ⟨_,(at_three c a len x p i).walk⟩

noncomputable def cutIso (r : Route P)
    (link : ∀ p, a.w.f (a.τ.f (a.σ.f p)) = r.link.f p)
    (track : P → P) (h : P → Nat)
    (paths : ∀ p, Steps (c.xH x) (x.f (c.headH p)) (track p) (h p))
    (out : ∀ i, ∃ p, Walk (c.xH x) i p)
    (res : ∀ p, Fin.ofNat 3 (h p) + Fin.ofNat 3 (duration a len (track p)) = r.res p) :
    Iso (Phase ((extend a len x).f ∘ (relay c a).thH len)) (r.States track) := by
  apply phaseIsoOfPaths (cut_link c a len x) (cut_out c a len x out)
  intro p
  have w := travel c a len x (paths p)
  rw [link] at w
  exact ⟨_,w,(mod_add _ _).trans (res p)⟩

#print axioms travel
#print axioms cutIso
end Count.Profile.Routing
