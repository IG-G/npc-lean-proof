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

/-! ### The size of the graph and its chromatic number

Section 171 states that the relation has fourteen edges, contains a
triangle and has chromatic number three. The first is a count, the
second and the third are the two halves of the chromatic number: the
colouring above is proper, and a triangle leaves no room for two
colours. Nothing here needs a finiteness library. -/

def all : List Label :=
  [unit, half, bd, ac, abcd, adbc, ab, cd, bc, ad]

theorem mem_all (l : Label) : l ∈ all := by cases l <;> decide

theorem length_all : all.length = 10 := by decide

/-- A strict order on the labels, used only to orient a pair. -/
def rank : Label → Nat
  | unit => 0 | half => 1 | bd => 2 | ac => 3 | abcd => 4
  | adbc => 5 | ab   => 6 | cd   => 7 | bc => 8 | ad   => 9

def joined (l k : Label) : Bool := test (read (table l)) (read (table k))

/-- Each unordered edge once: the pairs of distinct labels that the
relation joins, oriented by `rank`. -/
def edges : List (Label × Label) :=
  (all.flatMap fun l => all.map fun k => (l, k)).filter
    fun p => joined p.1 p.2 && decide (rank p.1 < rank p.2)

set_option maxHeartbeats 4000000 in
theorem edge_count : edges.length = 14 := by decide

theorem joined_irrefl (l : Label) : joined l l = false := by cases l <;> decide

theorem joined_symm (l k : Label) : joined l k = joined k l := by
  cases l <;> cases k <;> decide

/-- The three colours suffice: `colour` is a proper colouring. -/
theorem colour_proper (l k : Label) (h : joined l k = true) :
    colour l ≠ colour k := (relation l k).mp h |>.2

/-- Three colours are needed: the representatives form a triangle, so no
map that is constant on any two of them is a proper colouring. This is
stated for an arbitrary target, so it needs no count of colours. -/
theorem three_needed {α : Type} (f : Label → α)
    (proper : ∀ l k, joined l k = true → f l ≠ f k) :
    f unit ≠ f bd ∧ f bd ≠ f abcd ∧ f abcd ≠ f unit :=
  ⟨proper unit bd (by decide), proper bd abcd (by decide),
   proper abcd unit (by decide)⟩

#print axioms mem_all
#print axioms length_all
#print axioms edge_count
#print axioms joined_irrefl
#print axioms joined_symm
#print axioms colour_proper
#print axioms three_needed

#print axioms labels
#print axioms relation
#print axioms triangle
#print axioms colourable

end FourPositions
