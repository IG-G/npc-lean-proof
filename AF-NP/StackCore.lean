import Tape
import TileTime
import TreeCost

/-! Finite control with finitely many stacks of bits. Each transition
examines the top symbols and changes at most one stack. -/
namespace TreeTime.Stack

abbrev Bits := List Bool
abbrev Reg (k : Nat) := Fin (k+1)
abbrev Bank (k : Nat) := Reg k → Bits
abbrev Tops (k : Nat) := Reg k → Option Bool

inductive Op (k : Nat) where
  | nop
  | push (i : Reg k) (b : Bool)
  | pop (i : Reg k)
  deriving DecidableEq

variable {k : Nat}

def Op.apply : Op k → Bank k → Bank k
  | .nop, x => x
  | .push i b, x => fun j => if j = i then b :: x i else x j
  | .pop i, x => fun j => if j = i then (x i).tail else x j

def tops (x : Bank k) : Tops k := fun i => (x i).head?

def initial (k : Nat) (w : Bits) : Bank k := fun i => if i = 0 then w else []

structure Machine (k : Nat) (S : Type) where
  states : Lift.Cover S
  start : S
  step : S → Tops k → Bool → S × Op k
  stop : S → Option Bool

namespace Machine
variable {S : Type} (m : Machine k S)

def Det := ∀ s a, m.step s a false = m.step s a true

def next (s : S) (x : Bank k) (b : Bool) : S × Bank k :=
  let d := m.step s (tops x) b
  (d.1, d.2.apply x)

inductive Steps : S → Bank k → S → Bank k → Nat → Prop where
  | refl (s x) : Steps s x s x 0
  | cons {s x t y n} (b : Bool) (go : m.stop s = none)
      (rest : Steps (m.next s x b).1 (m.next s x b).2 t y n) :
      Steps s x t y (n+1)

def Halts (w : Bits) (b : Bool) (y : Bank k) (n : Nat) :=
  ∃ t, m.Steps m.start (initial k w) t y n ∧ m.stop t = some b

end Machine
end TreeTime.Stack
