import ProfileRoutingEuler

/-! Replace each open connection with a string of singleton sites.
The index of the last site is len p, so there are len p + 1 sites. -/
namespace Count.Profile.Routing
open Completion

variable {C P L : Type}

abbrev StringSite (len : P → Nat) := (p : P) × Fin (len p + 1)
abbrev Domain (C : Type) (len : P → Nat) := C ⊕ StringSite len
abbrev Site (C : Type) (len : Bank P → Nat) := Domain (Wide C P) len

def stringCover (l : Lift.Cover P) (len : P → Nat) : Lift.Cover (StringSite len) where
  xs := l.xs.flatMap fun p => (List.finRange (len p + 1)).map (Sigma.mk p)
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro p _
      exact List.Pairwise.map _ (fun _ _ h e => h (by simpa using e))
        (List.nodup_finRange _)
    · apply List.Pairwise.imp _ l.nodup
      intro i j ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq)
  all := by
    rintro ⟨p,i⟩
    exact List.mem_flatMap.mpr ⟨p,l.all p,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

def domainCover (m : Lift.Cover C) (l : Lift.Cover P) (len : P → Nat) :
    Lift.Cover (Domain C len) := GraphSAT.combine m (stringCover l len)

def siteCover (m : Lift.Cover C) (l : Lift.Cover P) (len : Bank P → Nat) :
    Lift.Cover (Site C len) := domainCover (wideCover m l) (bankCover l) len

def enter (len : P → Nat) : C ⊕ P → Domain C len :=
  Sum.map id fun p => ⟨p,0⟩

theorem enter_inj (len : P → Nat) : Function.Injective (@enter C P len) := by
  rintro (i | p) (j | q) <;> simp [enter]
  exact fun e _ => e

def thread (len : P → Nat) (f : C → C ⊕ P) (h : P → C) : Domain C len → Domain C len
  | .inl i => enter len (f i)
  | .inr ⟨p,i⟩ =>
    if e : i.val < len p then .inr ⟨p,⟨i.val + 1,by omega⟩⟩ else .inl (h p)

theorem thread_last {len : P → Nat} {f : C → C ⊕ P} {h : P → C} (p : P) :
    thread len f h (.inr ⟨p,Fin.last (len p)⟩) = .inl (h p) := by simp [thread]

theorem thread_next {len : P → Nat} {f : C → C ⊕ P} {h : P → C}
    (p : P) (k : Nat) (lt : k < len p) :
    thread len f h (.inr ⟨p,⟨k,by omega⟩⟩) = .inr ⟨p,⟨k+1,by omega⟩⟩ := by
  simp [thread,lt]

private theorem thread_surj (m : Lift.Cover C) (l : Lift.Cover P)
    (len : P → Nat) {f : C → C ⊕ P} {h : P → C}
    (inj : Function.Injective (close f h)) : Function.Surjective (thread len f h) := by
  have onto' := onto (GraphSAT.combine m l).xs (GraphSAT.combine m l).all inj
  have old (u : C ⊕ P) : ∃ v, thread len f h v = enter len u := by
    obtain ⟨i | p,rfl⟩ := onto' u
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨p,Fin.last (len p)⟩,thread_last _⟩
  rintro (i | ⟨p,⟨_ | n,lt⟩⟩)
  · exact old (.inl i)
  · exact old (.inr p)
  · exact ⟨_,thread_next p n (by omega)⟩

theorem thread_bij (m : Lift.Cover C) (l : Lift.Cover P)
    (len : P → Nat) {f : C → C ⊕ P} {h : P → C}
    (inj : Function.Injective (close f h)) : Bijective (thread len f h) := by
  have surj := thread_surj m l len inj
  let g (i) := Classical.choose (surj i)
  have right (i) : thread len f h (g i) = i := Classical.choose_spec (surj i)
  have g_inj := Function.LeftInverse.injective right
  have go := onto (domainCover m l len).xs (domainCover m l len).all g_inj
  refine ⟨?_,surj⟩
  intro i j eq
  obtain ⟨u,rfl⟩ := go i
  obtain ⟨v,rfl⟩ := go j
  rw [right,right] at eq
  exact congrArg g eq

def Core.thH (c : Core C P L) (len : P → Nat) := thread len c.H c.headH
def Core.thJ (c : Core C P L) (len : P → Nat) := thread len c.J c.headJ
def Core.label (c : Core C P L) (len : P → Nat) : Domain C len → L ⊕ StringSite len :=
  Sum.map c.part id

#print axioms thread_bij
end Count.Profile.Routing
