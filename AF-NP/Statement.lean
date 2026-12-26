import Tape

/-!
Every definition that the statement of
`TreeTime.TapeBridge.unrestricted_np_complete` (TapeTotal.lean) mentions,
apart from the one-tape machine of Tape.lean and the enumeration of
Cover.lean. This module imports nothing else from the development, so
these three files are all that has to be read to know what the theorem
states. None of the definitions below depends on the reduction.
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
