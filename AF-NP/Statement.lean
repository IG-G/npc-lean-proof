import Tape

/-!
Every definition that the statements of
`TreeTime.TapeBridge.unrestricted_np_complete` (TapeTotal.lean) and
`TreeTime.DefinitionAudit.finite_complete` (DefinitionAudit.lean) mention,
apart from the one-tape machine of Tape.lean and the enumeration of
Cover.lean. This module imports nothing else from the development, so
these three files are all that has to be read to know what the two
theorems state. None of the definitions below depends on the reduction.
-/
namespace TreeTime

/-- Polynomials with nonnegative integer coefficients, written as expressions. -/
inductive Poly where
  | X
  | lit (n : Nat)
  | add (p q : Poly)
  | mul (p q : Poly)

namespace Poly

instance : Add Poly := ⟨Poly.add⟩
instance : Mul Poly := ⟨Poly.mul⟩

@[simp] def val : Poly → Nat → Nat
  | .X, x => x
  | .lit n, _ => n
  | .add p q, x => p.val x + q.val x
  | .mul p q, x => p.val x * q.val x

@[simp] theorem val_add (p q : Poly) (x : Nat) :
    (p + q).val x = p.val x + q.val x := rfl

@[simp] theorem val_mul (p q : Poly) (x : Nat) :
    (p * q).val x = p.val x * q.val x := rfl

end Poly
end TreeTime

namespace Lift

variable {n : Nat}

structure Perm (α : Type) where
  f : α → α
  g : α → α
  left : ∀ i, g (f i) = i
  right : ∀ i, f (g i) = i

attribute [simp] Perm.left Perm.right

/-- Subtract one modulo n. An input i already implies n is positive. -/
def physical (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

end Lift

namespace Reduction
open Lift

/-- The unrestricted language on raw inputs. Positive degree is explicit.
The table is exactly the list of values of R² X R in physical order. -/
def Member (c : List Nat) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∃ R : Perm (Fin n),
    c = List.ofFn (fun i => (R.f (R.f (physical (R.f i)))).val)

end Reduction

/-! The bit format of a table. -/
namespace TreeTime.Binary

def odd (n : Nat) := decide (n % 2 = 1)

def digits (n : Nat) : List Bool :=
  if n = 0 then [] else digits (n / 2) ++ [true, odd n]
termination_by n
decreasing_by omega

def encode (c : List Nat) : List Bool := c.flatMap (fun n => digits n ++ [false])

structure State where
  rows : List Nat
  n : Nat
  dirty : Bool
  pending : Bool

def clear (r : List Nat) : State := ⟨r,0,false,false⟩

def step (clip : Nat → Nat) (s : State) (b : Bool) : State :=
  if s.pending then ⟨s.rows,clip (s.n + s.n + b.toNat),true,false⟩
  else if b then ⟨s.rows,s.n,true,true⟩
  else clear (s.n :: s.rows)

def scan (w : List Bool) := w.foldl (step id) (clear [])

def parse (w : List Bool) : Option (List Nat) :=
  if (scan w).dirty then none else some (scan w).rows.reverse

end TreeTime.Binary

namespace TreeTime
open Reduction

def Problem (w : List Bool) := ∃ c, Binary.parse w = some c ∧ Member c

end TreeTime

/-! The one-tape classes of `unrestricted_np_complete`. -/
namespace TreeTime.TapeBridge

abbrev Bits := List Bool

/-- A deterministic one-tape transducer. The halting state is absorbing,
the head returns to zero and the tape contains exactly the output word
in the input alphabet, followed by blanks. -/
def WritesWithin {S A : Type} (m : TapeMachine S A) (f : Bits → Bits)
    (time : Bits → Nat) : Prop :=
  Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
  (∀ s a, m.step s a false = m.step s a true) ∧
  (∀ s a b, m.accept s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
  ∀ w, ∃ t ≤ time w, ∀ z,
    let c := m.run w z t
    m.accept c.state = true ∧ c.head = 0 ∧ c.tape = (m.initial (f w)).tape

def Writes (f : Bits → Bits) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (q : Poly), WritesWithin m f (fun w => q.val w.length)

/-- Recognition with every branch halting. The recognizer has separate
accepting and rejecting halts and its input symbols are distinct and
nonblank. No clock appears in the definition of a successful run: every
sequence of choices must reach a halting state within one polynomial. -/
def Decides (L : Bits → Prop) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (halt : S → Bool) (q : Poly),
    Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
    (∀ s, m.accept s = true → halt s = true) ∧
    (∀ s a b, halt s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
    (∀ w z, ∃ t ≤ q.val w.length, halt (m.run w z t).state = true) ∧
    ∀ w, L w ↔ ∃ z t, m.accept (m.run w z t).state = true

end TreeTime.TapeBridge

/-! The elementary restatement of `finite_complete`: finite choice strings,
one observation time and ordinary bijections with modular arithmetic. -/
namespace TreeTime.DefinitionAudit

variable {n : Nat}

def Bij (f : Fin n → Fin n) : Prop :=
  Function.Injective f ∧ Function.Surjective f

def predMod (h : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ h⟩

def rows (c : Fin n → Fin n) := List.ofFn (fun i => (c i).val)

def Reachable (h : 0 < n) (c : Fin n → Fin n) : Prop :=
  ∃ r : Fin n → Fin n, Bij r ∧ ∀ i, c i = r (r (predMod h (r i)))

def Language (w : List Bool) : Prop :=
  ∃ (n : Nat) (h : 0 < n) (c : Fin n → Fin n),
    Bij c ∧ Binary.parse w = some (rows c) ∧ Reachable h c

/-- Only the first T choices can affect a run of T steps. -/
def extend {T : Nat} (u : Fin T → Bool) (j : Nat) :=
  if h : j < T then u ⟨j,h⟩ else false

/-- Look at one time T and use exactly T binary choices, with no existential
time parameter. All such runs must be halted at observation. -/
def FiniteNP (L : List Bool → Prop) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (halt : S → Bool) (c k : Nat),
    Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
    (∀ s, m.accept s = true → halt s = true) ∧
    (∀ s a b, halt s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
    ∀ w : List Bool,
      let T := c * (w.length+1)^k
      (∀ u : Fin T → Bool, halt (m.run w (extend u) T).state = true) ∧
      (L w ↔ ∃ u : Fin T → Bool, m.accept (m.run w (extend u) T).state = true)

/-- Only one fixed choice sequence is used to read the deterministic result.
The time depends on input length alone. -/
def FiniteMap (f : List Bool → List Bool) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (c k : Nat),
    Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
    (∀ s a, m.step s a false = m.step s a true) ∧
    (∀ s a b, m.accept s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
    ∀ w : List Bool,
      let r := m.run w (fun _ => false) (c * (w.length+1)^k)
      m.accept r.state = true ∧ r.head = 0 ∧ r.tape = (m.initial (f w)).tape

end TreeTime.DefinitionAudit
