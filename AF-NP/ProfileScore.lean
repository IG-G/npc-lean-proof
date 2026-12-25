import CountGraph

/-!
The six labels of the tripartite component on four positions. The second
coordinate distinguishes the two labels of a named colour. All products
act from right to left, with A, B, C, D numbered 0, 1, 2, 3 respectively.
-/
namespace Count.Profile
open FourPositions Colour

abbrev Six := Colour × Bool
abbrev Action := Point → Point

def p (a : Six) : Action := read (table (GraphLabels.chooseLabel a.1 a.2))
def D : Action := z ∘ z
def s : Action := read (table .bd)
def κ : Action := read (table .ab)
def F (a b : Six) : Action := p a ∘ p b
def edgeSource (a b : Six) : Action := z ∘ F b a

theorem involutions (a : Six) (i : Point) :
    p a (p a i) = i ∧ D (D i) = i ∧ s (s i) = i ∧ κ (κ i) = i ∧
      GraphSlots.back (z i) = i ∧ z (GraphSlots.back i) = i := by
  have hp := (criterion _).mp (labels (GraphLabels.chooseLabel a.1 a.2)).2 i
  refine ⟨hp,?_⟩
  cases i <;> decide

theorem F_inverse (a b : Six) (i : Point) : F a b (F b a i) = i := by
  change p a (p b (p b (p a i))) = i
  rw [(involutions b _).1,(involutions a _).1]

theorem copy_involution (a : Six) (i : Point) :
    D (p a i) = p a (D i) ∧ (D ∘ p a) ((D ∘ p a) i) = i := by
  obtain ⟨x,j⟩ := a
  cases x <;> cases j <;> cases i <;> decide

theorem edge_orders (a b : Six) (i : Point) :
    F a b (F a b (F a b (F a b i))) = i ∧
      (a.1 ≠ b.1 → edgeSource a b (edgeSource a b i) = i) := by
  obtain ⟨x,j⟩ := a
  obtain ⟨y,k⟩ := b
  cases x <;> cases y <;> cases j <;> cases k <;> cases i <;> decide

-- F b a is the inverse of F a b. The second action supplied to the
-- commutator is the inverse of the first.
def comm (a b : Six) (L inv : Action) : Action :=
  F a b ∘ L ∘ F b a ∘ inv

def U (a b : Six) : Action :=
  comm a b z GraphSlots.back ∘ κ ∘ comm a b s s ∘ κ

/-- Equal colours give the identity. Different colours give a
fixed-point-free involution, independently of the two label bits. -/
theorem score (a b : Six) (i : Point) :
    U a b (U a b i) = i ∧ (U a b i = i ↔ a.1 = b.1) := by
  obtain ⟨x,j⟩ := a
  obtain ⟨y,k⟩ := b
  cases x <;> cases y <;> cases j <;> cases k <;> cases i <;> decide

private def index : Point → Nat
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3

private def least (f : Action) (i : Point) : Nat :=
  if index i ≤ index (f i) ∧ index i ≤ index (f (f i)) ∧ index i ≤ index (f (f (f i)))
  then 1 else 0

/-- For a permutation of four points, i, f i, f² i, f³ i exhaust the
cycle through i. Count its least member once, including fixed points. -/
def cycles (f : Action) : Nat :=
  least f .A + least f .B + least f .C + least f .D

theorem score_cycles (a b : Six) :
    cycles (U a b) = if a.1 = b.1 then 4 else 2 := by
  obtain ⟨x,j⟩ := a
  obtain ⟨y,k⟩ := b
  cases x <;> cases y <;> cases j <;> cases k <;> decide

/-- At an occurrence the two copy values are p and Dp. -/
theorem copy_cycles (a : Six) :
    cycles (p a) + cycles (D ∘ p a) = if a.1 = yellow then 4 else 6 := by
  obtain ⟨x,j⟩ := a
  cases x <;> cases j <;> decide

def sources (a b : Six) := cycles (edgeSource a b) + cycles (edgeSource b a)
def edge (a b : Six) := cycles (F b a) + cycles (F a b) + sources a b

/-- On red-blue, red-yellow and blue-yellow edges the respective totals
are 10, 10 and 8. The two sources alone contribute 4, 6 and 6. -/
theorem edge_cycles (a b : Six) (h : a.1 ≠ b.1) :
    edge a b = (if a.1 = red ∨ b.1 = red then 10 else 8) ∧
      sources a b = (if a.1 = yellow ∨ b.1 = yellow then 6 else 4) := by
  revert h
  obtain ⟨x,j⟩ := a
  obtain ⟨y,k⟩ := b
  cases x <;> cases y <;> cases j <;> cases k <;> decide

#print axioms involutions
#print axioms F_inverse
#print axioms copy_involution
#print axioms edge_orders
#print axioms score
#print axioms score_cycles
#print axioms copy_cycles
#print axioms edge_cycles
end Count.Profile
