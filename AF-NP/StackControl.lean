import StackCore

/-! Finite control with one exit. A state reads all top symbols and one
choice bit, issues one operation, and either jumps or returns. Returning
from the left half of a sequence jumps directly to the right half. No
program counter or continuation stack is stored on the work tapes. -/
namespace TreeTime.Stack.Control

structure Code (k : Nat) where
  Q : Type
  cover : Lift.Cover Q
  start : Q
  step : Q → Tops k → Bool → Option Q × Op k

variable {k : Nat} {S : Type}

namespace Code

def one : Lift.Cover Unit := ⟨[()], by decide, by intro x; simp⟩

abbrev issue (op : Op k) : Code k where
  Q := Unit
  cover := one
  start := ()
  step _ _ _ := (none, op)

/-- Rename all destinations, including the exit. -/
def patch {Q R : Type} (f : Q → R) (out : Option R) (p : Option Q × Op k) :
    Option R × Op k :=
  (p.1.elim out (fun i => some (f i)),p.2)

variable (a b : Code k)

abbrev seq : Code k where
  Q := a.Q ⊕ b.Q
  cover := GraphSAT.combine a.cover b.cover
  start := .inl a.start
  step
    | .inl i,h,z => patch .inl (some (.inr b.start)) (a.step i h z)
    | .inr j,h,z => patch .inr none (b.step j h z)

abbrev branch (test : Tops k → Bool → Bool) : Code k where
  Q := Unit ⊕ a.Q ⊕ b.Q
  cover := GraphSAT.combine one (GraphSAT.combine a.cover b.cover)
  start := .inl ()
  step
    | .inl _,h,z => (some (.inr (if test h z then .inl a.start else .inr b.start)),.nop)
    | .inr (.inl i),h,z => patch (fun j => .inr (.inl j)) none (a.step i h z)
    | .inr (.inr i),h,z => patch (fun j => .inr (.inr j)) none (b.step i h z)

abbrev loop (done : Tops k → Bool) : Code k where
  Q := Unit ⊕ a.Q
  cover := GraphSAT.combine one a.cover
  start := .inl ()
  step
    | .inl _,h,_ => (if done h then none else some (.inr a.start),.nop)
    | .inr i,h,z => patch .inr (some (.inl ())) (a.step i h z)

def Det := ∀ i h, a.step i h false = a.step i h true

theorem det_issue (op : Op k) : (issue op).Det := fun _ _ => rfl

theorem det_seq (ha : a.Det) (hb : b.Det) : (a.seq b).Det := by
  rintro (i | j) h
  · simp only [seq,ha i h]
  · simp only [seq,hb j h]

theorem det_branch (test : Tops k → Bool) (ha : a.Det) (hb : b.Det) :
    (a.branch b (fun h _ => test h)).Det := by
  rintro (x | i | j) h
  · rfl
  · simp only [branch,ha i h]
  · simp only [branch,hb j h]

theorem det_loop (done : Tops k → Bool) (ha : a.Det) : (a.loop done).Det := by
  rintro (x | i) h
  · rfl
  · simp only [loop,ha i h]

end Code

/-- An embedding in an arbitrary larger machine. Each internal state
is live and each return targets the indicated external continuation.
The continuation itself need not halt. -/
structure Place (a : Code k) (m : Machine k S) where
  atState : a.Q → S
  exit : S
  active : ∀ i, m.stop (atState i) = none
  step : ∀ i h z, m.step (atState i) h z =
    ((a.step i h z).1.elim exit atState, (a.step i h z).2)

namespace Place
variable {m : Machine k S} {a b : Code k} {test : Tops k → Bool → Bool}
  {done : Tops k → Bool}

def entry (p : Place a m) := p.atState a.start

def left (p : Place (a.seq b) m) : Place a m where
  atState i := p.atState (.inl i)
  exit := p.atState (.inr b.start)
  active i := p.active _
  step i h z := by
    rw [p.step]
    simp only [Code.seq,Code.patch]
    cases (a.step i h z).1 <;> rfl

def right (p : Place (a.seq b) m) : Place b m where
  atState i := p.atState (.inr i)
  exit := p.exit
  active i := p.active _
  step i h z := by
    rw [p.step]
    simp only [Code.seq,Code.patch]
    cases (b.step i h z).1 <;> rfl

def yes (p : Place (a.branch b test) m) : Place a m where
  atState i := p.atState (.inr (.inl i))
  exit := p.exit
  active i := p.active _
  step i h z := by
    rw [p.step]
    simp only [Code.branch,Code.patch]
    cases (a.step i h z).1 <;> rfl

def no (p : Place (a.branch b test) m) : Place b m where
  atState i := p.atState (.inr (.inr i))
  exit := p.exit
  active i := p.active _
  step i h z := by
    rw [p.step]
    simp only [Code.branch,Code.patch]
    cases (b.step i h z).1 <;> rfl

def body (p : Place (a.loop done) m) : Place a m where
  atState i := p.atState (.inr i)
  exit := p.entry
  active i := p.active _
  step i h z := by
    rw [p.step]
    simp only [Code.loop,Code.patch]
    cases (a.step i h z).1 <;> rfl

theorem issue_step {op : Op k} (p : Place (Code.issue op) m) (h : Tops k) (z : Bool) :
    m.step p.entry h z = (p.exit,op) :=
  p.step _ h z

theorem branch_step (p : Place (a.branch b test) m) (h : Tops k) (z : Bool) :
    m.step p.entry h z = (if test h z then p.yes.entry else p.no.entry,.nop) := by
  rw [entry,p.step]
  simp only [Code.branch]
  split <;> rfl

theorem loop_step (p : Place (a.loop done) m) (h : Tops k) (z : Bool) :
    m.step p.entry h z = (if done h then p.exit else p.body.entry,.nop) := by
  rw [entry,p.step]
  simp only [Code.loop]
  split <;> rfl

end Place
end TreeTime.Stack.Control
