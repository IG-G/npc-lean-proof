import Sides

/-!
The deviation of the printed table, for Section 8 of the decision paper.

The deviation counts the points at which the target agrees neither with
the identity nor with the successor of the reference cycle. On the chart
of Section 178 that set is exactly the black points: the white points are
fixed by `C`, the green points are fixed by `backE` and therefore carry
`C` to the successor, and the three black points of each label do
neither. So the deviation is three times the number of labels, while the
degree grows with the white length `L`.

Since `encode` takes the bound `m` on the part numbers as a parameter and
asks only `0 < m` and `part i < m`, the rescaling of Section 8 needs no
new chart: instantiating `encode` at a larger `m` replaces the white
length `100 m` by a larger one with the same spacing facts.
-/
namespace Lift

open Boundary Boundary.Colour Point

namespace Chart

variable {I : Type} (s : Chart I)

/-- The successor of the reference cycle is the inverse of `X`, and
`X = E C⁻¹`, so the successor of `a` is `C (backE a)`. -/
theorem succ_eq (a : Point s) : s.X.g a = s.C (s.backE a) := rfl

/-- A point of the deviation set: `C` sends it neither to itself nor to
its successor. -/
def Deviates (a : Point s) : Prop := s.C a ≠ a ∧ s.C a ≠ s.X.g a

theorem inj_C : Function.Injective s.C := s.target.inj

/-- The deviation set is the set of black points. -/
theorem deviates_iff (a : Point s) : s.Deviates a ↔ s.colour a = B := by
  constructor
  · rintro ⟨h1, h2⟩
    cases e : s.colour a with
    | B => rfl
    | G => exact absurd (by rw [succ_eq, (s.fixD a).mp e]) h2
    | F => exact absurd ((s.fixC a).mp e) h1
  · intro e
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(s.fixC a).mpr h] at e; exact Colour.noConfusion e
    · rw [succ_eq] at h
      rw [(s.fixD a).mpr (s.inj_C h).symm] at e
      exact Colour.noConfusion e

/-- The deviation set as a Boolean test, for counting. -/
def isBlack (a : Point s) : Bool := s.colour a == B

theorem isBlack_iff (a : Point s) : s.isBlack a = true ↔ s.Deviates a := by
  rw [isBlack, beq_iff_eq, deviates_iff]

private theorem filter_nil (xs : List (Point s))
    (h : ∀ a ∈ xs, s.isBlack a = false) : xs.filter s.isBlack = [] :=
  List.filter_eq_nil_iff.mpr fun a ha => by
    rw [h a ha]; exact Bool.false_ne_true

/-- Each label contributes exactly its three black points: the three
heads of its block, the rest being green or white. -/
theorem isBlack_block (i : I) :
    (s.block i).filter s.isBlack = [A i, D i, Z i] := by
  rw [block, List.filter_cons_of_pos (by rfl), List.filter_cons_of_pos (by rfl),
    List.filter_cons_of_pos (by rfl)]
  refine congrArg (A i :: ·) (congrArg (D i :: ·) (congrArg (Z i :: ·) ?_))
  refine filter_nil s _ fun a ha => ?_
  simp only [List.mem_append, List.mem_ofFn] at ha
  rcases ha with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩ <;> rfl

/-- The deviation of the printed table is three times the number of
labels, whatever the widths are. -/
theorem black_count (l : Cover I) :
    ((s.cover l).xs.filter s.isBlack).length = 3 * l.xs.length := by
  change ((l.xs.flatMap s.block).filter s.isBlack).length = _
  induction l.xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
      s.isBlack_block i, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil, List.length_cons]
    omega

/-- The degree is at least the white length times the number of labels. -/
theorem degree_ge (l : Cover I) :
    3 * s.L * l.xs.length ≤ (s.cover l).xs.length := by
  rw [s.degree l]
  induction l.xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have e : 3 * s.L * (xs.length + 1) = 3 * s.L * xs.length + 3 * s.L :=
      Nat.mul_succ _ _
    omega

end Chart

#print axioms Chart.succ_eq
#print axioms Chart.deviates_iff
#print axioms Chart.isBlack_iff
#print axioms Chart.isBlack_block
#print axioms Chart.black_count
#print axioms Chart.degree_ge

end Lift
