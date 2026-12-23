import CountBase

/-! A rank-one interval criterion for integral combinations of generators.
The index type need not be finite. All endpoint tests are weak inequalities
except for flat coordinates, which must be strictly positive. -/
namespace GapLinearity

variable {I : Type}

/-- The slope is fixed for all directions of one diagram. After clearing
denominators the admissible parameters have the form shift + step * t. -/
structure Line (I : Type) where
  slope : I → Int
  lo : I
  hi : I
  up : 0 < slope lo
  down : slope hi < 0
  step : Int
  shift : Int
  positive : 0 < step
  period : step % 3 = 0
  off : shift % 3 ≠ 0

structure Piece (I : Type) where
  lift : I → Int
  lower : Int
  width : Nat

def Piece.add (p q : Piece I) : Piece I :=
  ⟨fun i => p.lift i + q.lift i,p.lower + q.lower,p.width + q.width⟩

namespace Line

variable (l : Line I)

def upper (p : Piece I) := p.lower + l.step * p.width

def atPoint (p : Piece I) (x : Int) (i : I) := p.lift i + l.slope i * x

structure Valid (p : Piece I) : Prop where
  aligned : p.lower % 3 = 0
  left : l.atPoint p p.lower l.lo = 0
  right : l.atPoint p (l.upper p) l.hi = 0
  low : ∀ i, 0 ≤ l.atPoint p p.lower i
  high : ∀ i, 0 ≤ l.atPoint p (l.upper p) i
  flat : ∀ i, l.slope i = 0 → 0 < p.lift i

def Allowed (p : Piece I) (t : Int) :=
  ∀ i, 0 < l.atPoint p (l.shift + l.step * t) i

private theorem upper_add (p q : Piece I) :
    l.upper (p.add q) = l.upper p + l.upper q := by
  simp only [upper, Piece.add, Int.natCast_add, Int.mul_add]
  omega

private theorem sum_val (p q : Piece I) (x y : Int) (i : I) :
    l.atPoint (p.add q) (x+y) i = l.atPoint p x i + l.atPoint q y i := by
  simp only [atPoint,Piece.add,Int.mul_add]
  omega

variable {l} {p q : Piece I}

theorem Valid.add (hp : l.Valid p) (hq : l.Valid q) : l.Valid (p.add q) := by
  constructor
  · change (p.lower + q.lower) % 3 = 0
    have := hp.aligned
    have := hq.aligned
    omega
  · change l.atPoint (p.add q) (p.lower + q.lower) _ = 0
    rw [sum_val,hp.left,hq.left]; rfl
  · rw [upper_add,sum_val,hp.right,hq.right]; rfl
  · intro i
    change 0 ≤ l.atPoint (p.add q) (p.lower + q.lower) i
    rw [sum_val]
    exact Int.add_nonneg (hp.low i) (hq.low i)
  · intro i
    rw [upper_add,sum_val]
    exact Int.add_nonneg (hp.high i) (hq.high i)
  · exact fun i h => Int.add_pos (hp.flat i h) (hq.flat i h)

/-- The nonzero combination is written as a head and a list with
repetition. A neutral head is allowed, including for the empty fibre. -/
theorem Valid.combine (hp : l.Valid p) (xs : List (Piece I))
    (h : ∀ x ∈ xs, l.Valid x) : l.Valid (xs.foldl Piece.add p) := by
  induction xs generalizing p with
  | nil => exact hp
  | cons x xs ih =>
    exact ih (hp.add (h x (by simp))) (fun y hy => h y (by simp [hy]))

theorem Valid.interval (hp : l.Valid p) (t : Int) :
    l.Allowed p t ↔ p.lower < l.shift + l.step * t ∧
      l.shift + l.step * t < l.upper p := by
  let x := l.shift + l.step * t
  change (∀ i, 0 < l.atPoint p x i) ↔ p.lower < x ∧ x < l.upper p
  constructor
  · intro h
    constructor
    · have a := h l.lo
      have b := hp.left
      unfold atPoint at a b
      exact (Int.mul_lt_mul_left l.up).mp (by omega)
    · have a := h l.hi
      have b := hp.right
      unfold atPoint at a b
      apply Classical.byContradiction
      intro contra
      have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt l.down) (Int.le_of_not_gt contra)
      omega
  · rintro ⟨lo,hi⟩ i
    unfold atPoint
    by_cases h : 0 < l.slope i
    · have a := hp.low i
      unfold atPoint at a
      have := Int.mul_lt_mul_of_pos_left lo h
      omega
    by_cases hn : l.slope i < 0
    · have a := hp.high i
      unfold atPoint at a
      have := Int.mul_lt_mul_of_neg_left hi hn
      omega
    have z : l.slope i = 0 := by omega
    rw [z,Int.zero_mul,Int.add_zero]
    exact hp.flat i z

def first (l : Line I) (p : Piece I) := (p.lower - l.shift) / l.step + 1

theorem Valid.bounds (hp : l.Valid p) (t : Int) :
    l.Allowed p t ↔ l.first p ≤ t ∧ t < l.first p + p.width := by
  rw [hp.interval]
  let q := (p.lower - l.shift) / l.step
  have eq := Int.emod_add_mul_ediv (p.lower - l.shift) l.step
  have lt := Int.emod_lt_of_pos (p.lower - l.shift) l.positive
  have ge := Int.emod_nonneg (p.lower - l.shift) (Int.ne_of_gt l.positive)
  have ne : (p.lower - l.shift) % l.step ≠ 0 := by
    intro h
    have mul : (l.step * q) % 3 = 0 := by
      rw [Int.mul_emod, l.period, Int.zero_mul]; rfl
    have := l.off
    have := hp.aligned
    unfold q at mul
    omega
  change p.lower < l.shift + l.step * t ∧
    l.shift + l.step * t < p.lower + l.step * p.width ↔
    q + 1 ≤ t ∧ t < q + 1 + p.width
  have lo : l.shift + l.step * q < p.lower := by unfold q; omega
  have hi : p.lower < l.shift + l.step * (q+1) := by
    rw [Int.mul_add,Int.mul_one]
    unfold q; omega
  constructor
  · rintro ⟨a,b⟩
    constructor
    · have h : q < t := (Int.mul_lt_mul_left l.positive).mp (by omega)
      omega
    · have h : t < q+1+p.width := by
        apply (Int.mul_lt_mul_left l.positive).mp
        rw [Int.mul_add l.step (q+1)]
        omega
      exact h
  · rintro ⟨a,b⟩
    have h := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt l.positive)
    have k : t ≤ q + p.width := by omega
    have g := Int.mul_le_mul_of_nonneg_left k (Int.le_of_lt l.positive)
    rw [Int.mul_add] at g
    omega

/-- Exactly width many admissible shifts, including the zero width case. -/
def Valid.indices (hp : l.Valid p) : Count.Iso (Fin p.width) {t // l.Allowed p t} where
  toFun i := ⟨l.first p + i.val, (hp.bounds _).mpr (by omega)⟩
  invFun t := ⟨(t.val - l.first p).toNat, by
    have := (hp.bounds _).mp t.property
    omega⟩
  left i := by
    apply Fin.ext
    dsimp
    omega
  right t := by
    apply Subtype.ext
    have := (hp.bounds _).mp t.property
    dsimp
    omega

#print axioms Valid.combine
#print axioms Valid.interval
#print axioms Valid.bounds
#print axioms Valid.indices
end Line
end GapLinearity
