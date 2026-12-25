import ProfileRoutingThreads

/-! Lifting the contracted cycles to the actual extended permutations. -/
namespace Count.Profile.Routing
open Completion

variable {C P L A B : Type}

private theorem from_section (l : Lift.Cover A) {f : A → A} (inj : Function.Injective f)
    (s : B → A) (hit : ∀ i, ∃ p, Reach f i (s p))
    (along : ∀ p q, Reach f (s p) (s q)) : Full f := by
  intro i j
  obtain ⟨p,hp⟩ := hit i
  obtain ⟨q,hq⟩ := hit j
  exact hp.trans ((along p q).trans (hq.symm l.xs l.all inj))

private theorem transfer {f : A → A} {r : B → B} (s : B → A)
    (along : ∀ p, Reach f (s p) (s (r p))) (full : Full r) :
    ∀ p q, Reach f (s p) (s q) := by
  intro p q
  induction full p q with
  | refl => exact .refl
  | step _ ih => exact ih.trans (along _)

def start (len : P → Nat) (p : P) : Domain C len := .inr ⟨p,0⟩

private theorem alongString {f : A → A} {n : Nat} (s : Fin (n+1) → A)
    (advance : ∀ k (lt : k < n), f (s ⟨k,by omega⟩) = s ⟨k+1,by omega⟩)
    (i : Fin (n+1)) : Reach f (s 0) (s i) := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact .refl
  | succ k ih =>
    have e := (ih (by omega)).step
    rw [advance k (by omega)] at e
    exact e

theorem reach_head (c : Core C P L) (len : P → Nat) (p : P) :
    Reach (c.thH len) (start len p) (.inl (c.headH p)) := by
  have t := alongString (f := c.thH len) (fun i : Fin (len p+1) => .inr ⟨p,i⟩)
    (thread_next p) (Fin.last (len p))
  exact thread_last (len := len) (f := c.H) (h := c.headH) p ▸ t.step

theorem reach_H {c : Core C P L} (len : P → Nat) {i p} (w : Walk c.H i p) :
    Reach (c.thH len) (.inl i) (start len p) := by
  induction w with
  | @stop i p e =>
    have h : c.thH len (.inl i) = start len p := by simp [Core.thH,thread,e,enter,start]
    exact h ▸ Reach.step (f := c.thH len) (x := .inl i) .refl
  | @step i j p e _ ih =>
    have h : c.thH len (.inl i) = .inl j := by simp [Core.thH,thread,e,enter]
    exact Reach.trans (h ▸ Reach.step (f := c.thH len) (x := .inl i) .refl) ih

private theorem hit_H {c : Core C P L} (ok : Good c)
    (m : Lift.Cover C) (l : Lift.Cover P) (len : P → Nat) :
    ∀ i, ∃ p, Reach (c.thH len) i (start len p) := by
  rintro (i | ⟨p,i⟩)
  · obtain ⟨p,hp⟩ := ok.out i
    exact ⟨p,reach_H len hp⟩
  · have t := alongString (f := c.thH len) (fun j : Fin (len p+1) => .inr ⟨p,j⟩)
      (thread_next p) i
    have d := domainCover m l len
    exact ⟨p,t.symm d.xs d.all (thread_bij m l len ok.hinj).1⟩

theorem full_H {c : Core C P L} (ok : Good c) (m : Lift.Cover C) (l : Lift.Cover P)
    (a : Plan P) (full : Full a.σ.f) (h : ∀ p, Walk c.H (c.headH (a.w.f p)) (a.σ.f p))
    (len : Bank P → Nat) : Full ((relay c a).thH len) := by
  let d := domainCover (wideCover m l) (bankCover l) len
  have inj := (thread_bij (wideCover m l) (bankCover l) len (ok.relay_good a).hinj).1
  let s := start (C := Wide C P) len
  let f := (relay c a).thH len
  apply from_section d inj s (hit_H (ok.relay_good a) (wideCover m l) (bankCover l) len)
  have link {p q} (w : Walk (relay c a).H ((relay c a).headH p) q) :
      Reach f (s p) (s q) := (reach_head _ _ _).trans (reach_H _ w)
  have first (p : P) : Reach f (s (one p)) (s (two p)) := link (.stop rfl)
  have second (p : P) : Reach f (s (two p)) (s (three p)) := link (.stop rfl)
  have across (p : P) : Reach f (s (three p)) (s (one (a.σ.f p))) :=
    link (enlarge_walk (h p))
  have circ := transfer (f := f) (s ∘ one)
    (fun p => (first p).trans ((second p).trans (across p))) full
  have near (b : Bank P) : ∃ p, Reach f (s (one p)) (s b) := by
    rcases b with p | p | p
    · exact ⟨p,.refl⟩
    · exact ⟨p,first p⟩
    · exact ⟨p,(first p).trans (second p)⟩
  intro b c
  obtain ⟨p,hp⟩ := near b
  obtain ⟨q,hq⟩ := near c
  exact (hp.symm d.xs d.all inj).trans ((circ p q).trans hq)


def Core.altThread (c : Core C P L) (len : P → Nat) :
    Domain C len × Bool → Domain C len × Bool
  | (i,false) => (c.thH len i,true)
  | (i,true) => (c.thJ len i,false)

private theorem altThread_inj {c : Core C P L} (ok : Good c)
    (m : Lift.Cover C) (l : Lift.Cover P) (len : P → Nat) :
    Function.Injective (c.altThread len) := by
  have h : Function.Injective (c.thH len) := (thread_bij m l len ok.hinj).1
  have j : Function.Injective (c.thJ len) := (thread_bij m l len ok.jinj).1
  rintro ⟨i,_|_⟩ ⟨k,_|_⟩ <;> simp [Core.altThread,h.eq_iff,j.eq_iff]

def startAlt (len : P → Nat) (p : P × Bool) : Domain C len × Bool :=
  (start len p.1,!p.2)

private def internal (len : P → Nat) (i : C × Bool) : Domain C len × Bool :=
  (.inl i.1,i.2)

private theorem altStep (c : Core C P L) (len : P → Nat) (i : C × Bool) :
    c.altThread len (internal len i) =
      Sum.elim (internal len) (startAlt len) (c.alt i) := by
  rcases i with ⟨i,_|_⟩
  · cases e : c.H i <;>
      simp [Core.altThread,Core.thH,thread,internal,Core.alt,startAlt,enter,start,e]
  · cases e : c.J i <;>
      simp [Core.altThread,Core.thJ,thread,internal,Core.alt,startAlt,enter,start,e]

private theorem reach_alt {c : Core C P L} (len : P → Nat)
    {i p} (w : Walk c.alt i p) :
    Reach (c.altThread len) (internal len i) (startAlt len p) := by
  induction w with
  | @stop i p e =>
    have h := Reach.step (f := c.altThread len) (x := internal len i) .refl
    rw [altStep,e] at h
    exact h
  | @step i j p e _ ih =>
    have h := Reach.step (f := c.altThread len) (x := internal len i) .refl
    rw [altStep,e] at h
    exact h.trans ih

/-- The exit phase stored by Core.alt is the phase just before entering
the string. The first singleton uses the opposite phase. -/
def flip (k : Nat) := decide (k % 2 = 0)

private theorem flip_next (k : Nat) : flip (k+1) = !(flip k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [flip,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

private theorem alongAlt (c : Core C P L) (len : P → Nat)
    (p : P) (b : Bool) (i : Fin (len p+1)) :
    Reach (c.altThread len) (startAlt len (p,b)) (.inr ⟨p,i⟩,flip i.val ^^ b) := by
  let s (j : Fin (len p+1)) : Domain C len × Bool := (.inr ⟨p,j⟩,flip j.val ^^ b)
  have e : startAlt (C := C) len (p,b) = s 0 := by cases b <;> rfl
  rw [e]
  apply alongString s _ i
  intro k lt
  simp only [s,flip_next]
  cases h : flip k <;> cases b <;>
    simp [Core.altThread,Core.thH,Core.thJ,thread,lt]

private theorem reach_alt_head (c : Core C P L) (len : P → Nat) (p : P) (b : Bool) :
    Reach (c.altThread len) (startAlt len (p,b))
      (internal len (c.headAlt (p,flip (len p) ^^ b))) := by
  have h := (alongAlt c len p b (Fin.last (len p))).step
  simp only [Fin.val_last] at h
  cases e : flip (len p) ^^ b <;>
    simpa [e,Core.altThread,Core.thH,Core.thJ,thread_last,internal,Core.headAlt] using h

private theorem hit_alt {c : Core C P L} (ok : Good c)
    (m : Lift.Cover C) (l : Lift.Cover P) (len : P → Nat) :
    ∀ i, ∃ p, Reach (c.altThread len) i (startAlt len p) := by
  rintro ⟨i | ⟨p,i⟩,b⟩
  · obtain ⟨q,hq⟩ := ok.alt (i,b)
    exact ⟨q,reach_alt len hq⟩
  · have t := alongAlt c len p (flip i.val ^^ b) i
    rw [show (flip i.val ^^ (flip i.val ^^ b)) = b by simp] at t
    let d := GraphSlots.cross (domainCover m l len) GraphSlots.bits
    exact ⟨_,t.symm d.xs d.all (altThread_inj ok m l len)⟩

private theorem project {c : Core C P L} {len : P → Nat}
    (h : Full (c.altThread len)) : Full (c.thH len ∘ c.thJ len) := by
  intro i j
  have aux {x} (r : Reach (c.altThread len) (i,true) x) :
      Reach (c.thH len ∘ c.thJ len) i (if x.2 then x.1 else c.thH len x.1) := by
    induction r with
    | refl => exact .refl
    | @step t _ ih =>
      rcases t with ⟨t,_|_⟩
      · exact ih
      · exact ih.step
  exact aux (h (i,true) (j,true))

theorem full_HJ {c : Core C P L} (ok : Good c) (m : Lift.Cover C) (l : Lift.Cover P)
    (len : P → Nat) (path : Lift.Perm (P × Bool))
    (walk : ∀ p, Walk c.alt (c.headAlt p) (path.f p))
    (full : Full (run path.f id (flip ∘ len))) : Full (c.thH len ∘ c.thJ len) := by
  apply project
  apply from_section (GraphSlots.cross (domainCover m l len) GraphSlots.bits)
    (altThread_inj ok m l len) (startAlt len) (hit_alt ok m l len)
  apply transfer _ _ full
  rintro ⟨p,b⟩
  exact (reach_alt_head c len p b).trans (reach_alt len (walk _))

#print axioms full_H
#print axioms full_HJ
end Count.Profile.Routing
