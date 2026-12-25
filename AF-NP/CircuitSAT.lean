import GraphSAT

/-!
Ground Boolean constraints to three-literal clauses.
Each wire has exactly one Boolean variable. A gate contributes a fixed
block of three clauses. Shared wires, repeated inputs, free wires and
even cyclic constraints are allowed in this local equivalence.
-/
namespace CircuitSAT
open GraphSAT GraphSAT.Pos

variable {V G : Type}

inductive Gate (V : Type) where
  | nand (x y z : V)
  | pin (x : V) (b : Bool)
  deriving DecidableEq

namespace Gate

def Holds (g : Gate V) (a : V → Bool) : Prop :=
  match g with
  | .nand x y z => a z = !(a x && a y)
  | .pin x b => a x = b

/-- A true sign negates a literal. For NAND the first clause excludes
three true wires. The other two require the output when either input
is false. Repeating literals fills all three slots. -/
def clauses : Gate V → Formula V Pos
  | .nand x y z => three
      (three (x,true) (y,true) (z,true))
      (three (x,false) (z,false) (z,false))
      (three (y,false) (z,false) (z,false))
  | .pin x b => fun _ _ => (x,!b)

def Satisfied (a : V → Bool) (row : Pos → V × Bool) : Prop :=
  evalLit a (row left) = true ∨ evalLit a (row mid) = true ∨
    evalLit a (row right) = true

private theorem all_three (P : Pos → Prop) :
    (∀ i, P i) ↔ P left ∧ P mid ∧ P right := by
  constructor
  · intro h
    exact ⟨h left,h mid,h right⟩
  · rintro ⟨l,m,r⟩ i
    cases i <;> assumption

theorem correct (g : Gate V) (a : V → Bool) :
    g.Holds a ↔ ∀ i, Satisfied a (g.clauses i) := by
  rw [all_three]
  cases g with
  | nand x y z =>
    simp only [Holds, Satisfied, clauses, three, evalLit]
    cases a x <;> cases a y <;> cases a z <;> decide
  | pin x b =>
    simp only [Holds, Satisfied, clauses, evalLit]
    cases a x <;> cases b <;> decide

end Gate

structure Network (V G : Type) where
  gate : G → Gate V

namespace Network
variable (net : Network V G)

def Holds (a : V → Bool) := ∀ g, (net.gate g).Holds a

def Sat := ∃ a : V → Bool, net.Holds a

def formula : Formula V (G × Pos) := fun p => (net.gate p.1).clauses p.2

theorem assignment (a : V → Bool) :
    net.Holds a ↔ ∀ p, Gate.Satisfied a (net.formula p) := by
  constructor
  · intro h p
    exact ((net.gate p.1).correct a).mp (h p.1) p.2
  · intro h g
    exact ((net.gate g).correct a).mpr (fun i => h (g,i))

theorem correct : net.Sat ↔ GraphSAT.Sat net.formula :=
  ⟨fun ⟨a,h⟩ => ⟨a,(net.assignment a).mp h⟩,
   fun ⟨a,h⟩ => ⟨a,(net.assignment a).mpr h⟩⟩

/-- The variable cover is unchanged. For each gate use the same local order. -/
def clauses (gates : Lift.Cover G) : Lift.Cover (G × Pos) :=
  GraphSlots.cross gates positions

theorem clause_count (gates : Lift.Cover G) :
    (clauses gates).xs.length = 3 * gates.xs.length := by
  rw [clauses, GraphSlots.cross_length, Nat.mul_comm]
  rfl

theorem edge_count (wires : Lift.Cover V) (gates : Lift.Cover G) :
    (GraphSAT.edges wires (clauses gates)).xs.length =
      3 + 3 * wires.xs.length + 45 * gates.xs.length := by
  rw [GraphSAT.edge_count, clause_count]
  omega

#print axioms Gate.correct
#print axioms assignment
#print axioms correct
#print axioms clause_count
#print axioms edge_count

end Network
end CircuitSAT
