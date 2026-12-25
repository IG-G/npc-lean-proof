/-
Section 171. Check the complete relation, including the converse for
arbitrary maps on four points. Lean 4.36.0, default imports only.
-/
namespace FourPositions

inductive Point where
  | A | B | C | D
  deriving DecidableEq

open Point

def z : Point → Point
  | A => B
  | B => C
  | C => D
  | D => A

structure Row where
  a : Point
  b : Point
  c : Point
  d : Point
  deriving DecidableEq

def read (r : Row) : Point → Point
  | A => r.a
  | B => r.b
  | C => r.c
  | D => r.d

def row (p : Point → Point) : Row := ⟨p A, p B, p C, p D⟩

theorem read_row (p : Point → Point) : read (row p) = p := by
  funext i
  cases i <;> rfl

def squareOne (p : Point → Point) : Bool :=
  decide (row (p ∘ p) = row id)

theorem criterion (p : Point → Point) : squareOne p = true ↔ ∀ i, p (p i) = i := by
  simp only [squareOne, decide_eq_true_eq]
  constructor
  · intro h i
    have e := congrArg read h
    rw [read_row, read_row] at e
    exact congrFun e i
  · intro h
    exact congrArg row (show p ∘ p = id from funext h)

inductive Label where
  | unit | half | bd | ac | abcd | adbc | ab | cd | bc | ad
  deriving DecidableEq

open Label

def table : Label → Row
  | unit => ⟨A,B,C,D⟩
  | half => ⟨C,D,A,B⟩
  | bd   => ⟨A,D,C,B⟩
  | ac   => ⟨C,B,A,D⟩
  | abcd => ⟨B,A,D,C⟩
  | adbc => ⟨D,C,B,A⟩
  | ab   => ⟨B,A,C,D⟩
  | cd   => ⟨A,B,D,C⟩
  | bc   => ⟨A,C,B,D⟩
  | ad   => ⟨D,B,C,A⟩

def tag : Row → Label
  | ⟨C,D,A,B⟩ => half
  | ⟨A,D,C,B⟩ => bd
  | ⟨C,B,A,D⟩ => ac
  | ⟨B,A,D,C⟩ => abcd
  | ⟨D,C,B,A⟩ => adbc
  | ⟨B,A,C,D⟩ => ab
  | ⟨A,B,D,C⟩ => cd
  | ⟨A,C,B,D⟩ => bc
  | ⟨D,B,C,A⟩ => ad
  | _ => unit

theorem labels (l : Label) :
    tag (table l) = l ∧ squareOne (read (table l)) = true := by
  cases l <;> decide

set_option maxHeartbeats 3000000 in
theorem exhaustive (r : Row) : squareOne (read r) = true → table (tag r) = r := by
  obtain ⟨a,b,c,d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem identify (p : Point → Point) (h : ∀ i, p (p i) = i) :
    read (table (tag (row p))) = p := by
  have inv := (criterion p).mpr h
  have e := exhaustive (row p)
  rw [read_row] at e
  rw [e inv, read_row]

inductive Colour where
  | red | blue | yellow
  deriving DecidableEq

open Colour

def colour : Label → Colour
  | unit | half | ab | bc => red
  | bd | ac | cd | ad => blue
  | abcd | adbc => yellow

def component : Label → Nat
  | ab | cd => 1
  | bc | ad => 2
  | _ => 0

def representative : Colour → Label
  | red => unit
  | blue => bd
  | yellow => abcd

def test (p q : Point → Point) : Bool :=
  squareOne (z ∘ q ∘ p) && squareOne (z ∘ p ∘ q)

set_option maxHeartbeats 2000000 in
theorem relation (l k : Label) :
    test (read (table l)) (read (table k)) = true ↔
      component l = component k ∧ colour l ≠ colour k := by
  cases l <;> cases k <;> decide

theorem triangle (a b : Colour) :
    test (read (table (representative a))) (read (table (representative b))) = true
    ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem colourable (p q : Point → Point)
    (hp : ∀ i, p (p i) = i) (hq : ∀ i, q (q i) = i) (h : test p q = true) :
    colour (tag (row p)) ≠ colour (tag (row q)) := by
  have e := relation (tag (row p)) (tag (row q))
  rw [identify p hp, identify q hq] at e
  exact (e.mp h).2

#print axioms labels
#print axioms relation
#print axioms triangle
#print axioms colourable

end FourPositions
