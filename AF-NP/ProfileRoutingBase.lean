import ProfileAudit

/-! Open tables for the relay construction in profile-realization.md.
An output in the right summand names the string to be entered. -/
namespace Count.Profile.Routing

variable {C P L : Type}

structure Core (C P L : Type) where
  H : C → C ⊕ P
  J : C → C ⊕ P
  headH : P → C
  headJ : P → C
  part : C → L

def close (f : C → C ⊕ P) (h : P → C) : C ⊕ P → C ⊕ P :=
  Sum.elim f (Sum.inl ∘ h)

inductive Walk (f : C → C ⊕ P) : C → P → Prop where
  | stop {i p} : f i = .inr p → Walk f i p
  | step {i j p} : f i = .inl j → Walk f j p → Walk f i p

/-- False requests H and true requests J. An exit remembers the phase
used to enter the string, so the first singleton will use its opposite. -/
def Core.alt (c : Core C P L) : C × Bool → C × Bool ⊕ P × Bool
  | (i, false) => Sum.map (fun j => (j,true)) (fun p => (p,false)) (c.H i)
  | (i, true) => Sum.map (fun j => (j,false)) (fun p => (p,true)) (c.J i)

def Core.headAlt (c : Core C P L) : P × Bool → C × Bool
  | (p, false) => (c.headH p,true)
  | (p, true) => (c.headJ p,false)

structure Good (c : Core C P L) : Prop where
  hinj : Function.Injective (close c.H c.headH)
  jinj : Function.Injective (close c.J c.headJ)
  out : ∀ i, ∃ p, Walk c.H i p
  alt : ∀ i, ∃ p, Walk c.alt i p

def Fits (c : Core C P L) (x : Lift.Perm C) : Prop :=
  (∀ i, c.part (x.f i) = c.part i) ∧
  (∀ i, Sum.map (x.f ∘ x.f) id (c.H (x.f i)) = c.J i) ∧
  (∀ p, x.f (x.f (c.headH p)) = c.headJ p)

def Solutions (c : Core C P L) := {x : Lift.Perm C // Fits c x}

end Count.Profile.Routing
