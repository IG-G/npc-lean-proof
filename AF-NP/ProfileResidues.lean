import ProfileScore

/-!
Lengths modulo three on the four-position comparison word.
All counts here refer to cycles of the return on the cut. The passage
to paths of the partition permutation is explained in bivariate-residues.md.
-/
namespace Count.Profile.Residues
open FourPositions Colour

abbrev Pattern := Point → Fin 3

/-- The subscript names the point paired with position 0. -/
def M₁ : Action := read (table .abcd)
def M₂ : Action := D
def M₃ : Action := read (table .adbc)

def byColour : Colour → Colour → Action
  | red, blue | blue, red => M₂
  | red, yellow | yellow, red => M₁
  | blue, yellow | yellow, blue => M₃
  | _, _ => id

/-- The two auxiliary bits do not affect the labelled return. -/
theorem return_action (a b : Six) : U a b = byColour a.1 b.1 := by
  obtain ⟨x,j⟩ := a
  obtain ⟨y,k⟩ := b
  funext i
  cases x <;> cases y <;> cases j <;> cases k <;> cases i <;> decide

private def index : Point → Nat
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3

def hit (j : Fin 3) : Nat := if j = 0 then 1 else 0

private def atPoint (r : Pattern) (f : Action) (i : Point) : Nat :=
  if f i = i then hit (r i)
  else if index i < index (f i) then hit (r i + r (f i)) else 0

/-- For an involution, count each orbit once at its least point if the
sum of the residues around that orbit vanishes. -/
def divisible (r : Pattern) (f : Action) : Nat :=
  atPoint r f .A + atPoint r f .B + atPoint r f .C + atPoint r f .D

theorem matching_counts (r : Pattern) :
    divisible r id = hit (r .A) + hit (r .B) + hit (r .C) + hit (r .D) ∧
    divisible r M₁ = hit (r .A + r .B) + hit (r .C + r .D) ∧
    divisible r M₂ = hit (r .A + r .C) + hit (r .B + r .D) ∧
    divisible r M₃ = hit (r .A + r .D) + hit (r .B + r .C) :=
  ⟨rfl,rfl,rfl,rfl⟩

def row (a b c d : Fin 3) : Pattern
  | .A => a
  | .B => b
  | .C => c
  | .D => d

private theorem all_rows (P : Pattern → Prop)
    (h : ∀ a b c d, P (row a b c d)) (r : Pattern) : P r := by
  have hr : r = row (r .A) (r .B) (r .C) (r .D) := by funext i; cases i <;> rfl
  rw [hr]
  exact h _ _ _ _

def mult (r : Pattern) (v : Fin 3) : Nat :=
  (if r .A = v then 1 else 0) + (if r .B = v then 1 else 0) +
  (if r .C = v then 1 else 0) + (if r .D = v then 1 else 0)

def sorted (a b c : Nat) : Nat × Nat × Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

/-- Indexed by the number of zeros and the smaller nonzero multiplicity. -/
def lookup : Nat → Nat → Nat × Nat × Nat
  | 4, 0 => (2,2,2)
  | 3, 0 => (1,1,1)
  | 2, 0 => (0,0,1)
  | 2, 1 => (0,0,2)
  | 1, 0 => (0,0,0)
  | 1, 1 => (0,1,1)
  | 0, 0 => (0,0,0)
  | 0, 1 => (1,1,1)
  | 0, 2 => (0,2,2)
  | _, _ => (0,0,0)

def robust (r : Pattern) : Prop :=
  divisible r M₁ = divisible r M₂ ∧ divisible r M₂ = divisible r M₃

instance (r : Pattern) : Decidable (robust r) := by unfold robust; infer_instance

/-- Full sorted matching table, robustness criterion, and uniqueness of
the pattern changing the divisible count by one with unchanged cube count. -/
theorem classification (r : Pattern) :
    divisible r id = mult r 0 ∧
    sorted (divisible r M₁) (divisible r M₂) (divisible r M₃) =
      lookup (mult r 0) (min (mult r 1) (mult r 2)) ∧
    (robust r ↔ 3 ≤ max (mult r 0) (max (mult r 1) (mult r 2))) ∧
    (robust r ∧ divisible r M₁ = divisible r id + 1 ↔
      mult r 0 = 0 ∧ min (mult r 1) (mult r 2) = 1) := by
  revert r
  apply all_rows
  decide

def mark (t : Bool) : Pattern := row (if t then 2 else 1) 1 1 1

/-- For an involutive return, each cycle contributes one after cubing,
plus two more precisely when its full length is divisible by three. -/
def cubeCount (r : Pattern) (f : Action) := cycles f + 2 * divisible r f

theorem mark_counts (a b : Six) (t : Bool) :
    divisible (mark t) (U a b) = (if a.1 = b.1 then 0 else if t then 1 else 0) ∧
    cubeCount (mark t) (U a b) = (if a.1 = b.1 then 4 else if t then 4 else 2) := by
  rw [return_action]
  obtain ⟨x,j⟩ := a
  obtain ⟨y,k⟩ := b
  cases x <;> cases y <;> cases j <;> cases k <;> cases t <;> decide

/-- Four public patterns on the normalized exits B, D, F, H in order.
The other four stages have residue zero. -/
structure Even where
  atB : Pattern := fun _ => 0
  atD : Pattern := fun _ => 0
  atF : Pattern := fun _ => 0
  atH : Pattern := fun _ => 0

/-- Traversal from normalized exit H. Each of the four sampled
coordinates is a permutation of the starting coordinate. -/
def Even.pull (w : Even) (a b : Six) (i : Point) : Fin 3 :=
  let j := F b a (s (κ i))
  let k := F a b (s j)
  let l := F b a (GraphSlots.back (κ k))
  w.atH i + w.atB j + w.atD k + w.atF l

theorem even_return (a b : Six) (i : Point) :
    let j := F b a (s (κ i))
    let k := F a b (s j)
    let l := F b a (GraphSlots.back (κ k))
    F a b (z l) = U a b i := rfl

/-- Public choices and their two divisible counts (equal, different). -/
def examples : List (Even × Nat × Nat) :=
  [({atH := row 1 1 1 1}, 0, 0),
   ({atH := row 2 1 1 1}, 0, 1),
   ({atB := row 1 1 2 2}, 0, 2),
   ({atH := row 0 1 1 1}, 1, 0),
   ({atB := row 0 2 1 1}, 1, 1),
   ({atB := row 0 2 1 0, atD := row 0 0 1 0, atH := row 2 0 0 0}, 1, 2),
   ({atB := row 0 0 1 1}, 2, 0),
   ({atB := row 0 0 1 2, atD := row 2 0 2 0}, 2, 1),
   ({atB := row 2 1 1 0, atD := row 1 0 1 0}, 2, 2),
   ({atB := row 0 0 1 1, atD := row 2 0 0 0, atF := row 2 2 0 0, atH := row 2 0 0 0}, 3, 0),
   ({atH := row 0 0 0 1}, 3, 1),
   ({atB := row 0 2 2 0, atF := row 0 1 1 0}, 4, 0),
   ({}, 4, 2)]

theorem examples_valid (a b : Six) :
    examples.map (fun x => divisible (x.1.pull a b) (U a b)) =
    examples.map (fun x => if a.1 = b.1 then x.2.1 else x.2.2) := by
  obtain ⟨x,j⟩ := a
  obtain ⟨y,k⟩ := b
  cases x <;> cases y <;> cases j <;> cases k <;> decide

#print axioms even_return
#print axioms examples_valid
#print axioms return_action
#print axioms matching_counts
#print axioms classification
#print axioms mark_counts
end Count.Profile.Residues
