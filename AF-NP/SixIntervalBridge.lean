import SixIntervalKernel
import SixIntervalDirections

/-! The interval criterion specialized to integral arc extensions.
For each score the homogeneous system has just the indicated slope.
The signed lift and its shift have been multiplied by six. Thus the
actual integral arc lengths are half the shifted coordinates. -/
namespace Six.Endpoints
open GapLinearity

set_option maxHeartbeats 600000

private theorem scale (h : Score) :
    (line h).shift = 4 ∧ (line h).step = 6 := by
  revert h
  decide +kernel

private theorem residue (h : Score) (i : I) :
    let r := (pattern h).r[i.val]?.getD 0
    0 < r ∧ r ≤ 3 := by
  revert h i
  decide +kernel

private theorem divisibility (h : Score) (d : Dir) (i : I) :
    (generator h d).lift i % 6 = 0 := by
  revert h d i
  decide +kernel

private theorem row_add (p : Pat) (u v : I → Int) (i : I) :
    row p (fun j => u j + v j) i = row p u i + row p v i := by
  unfold row
  induction p.rows[i.val]?.getD [] with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    omega

private theorem row_mul (p : Pat) (u : I → Int) (x : Int) (i : I) :
    row p (fun j => u j * x) i = row p u i * x := by
  unfold row
  induction p.rows[i.val]?.getD [] with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Int.add_mul]

private theorem row_doubled (p : Pat) (q : Vec) (i : I) :
    row p (fun j => 2 * p.seg q j) i =
      2 * (cost (p.seg q) (p.rows[i.val]?.getD []) : Int) := by
  unfold row cost
  induction p.rows[i.val]?.getD [] with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    omega

private def sumPiece (h : Score) : List Dir → Piece I
  | [] => ⟨fun _ => 0,0,0⟩
  | d :: xs => (generator h d).add (sumPiece h xs)

private theorem width_eq (h : Score) (xs : List Dir) :
    (sumPiece h xs).width = xs.countP (fun d => d.val == h.val) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    simp only [sumPiece,Piece.add,ih,List.countP_cons,generator,beq_iff_eq]
    split <;> omega

private theorem good (h : Score) (d : Dir) (xs : List Dir) :
    (line h).Valid (sumPiece h (d::xs)) := by
  induction xs generalizing d with
  | nil =>
    have e : sumPiece h [d] = generator h d := by
      simp [sumPiece,Piece.add]
    rw [e]
    exact valid h d
  | cons j ds ih => exact (valid h d).add (ih j)

private theorem div_six (h : Score) (xs : List Dir) (i : I) :
    (sumPiece h xs).lift i % 6 = 0 := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    change ((generator h d).lift i + (sumPiece h ds).lift i) % 6 = 0
    rw [Int.add_emod, ih, divisibility]
    rfl

private theorem sum_lift (h : Score) (xs : List Dir) (i : I) :
    row (pattern h) (sumPiece h xs).lift i = 6 * (sumGaps xs i : Int) := by
  induction xs with
  | nil =>
    change row _ (fun _ => 0) _ = 0
    unfold row
    induction (pattern h).rows[i.val]?.getD [] with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  | cons d ds ih =>
    simp only [sumPiece,Piece.add,row_add,ih,(signed_data h i).2.2 d,sumGaps]
    omega


private theorem bounds (h : Score) (xs : List Dir) (t : Int) :
    let l := line h
    let p := sumPiece h xs
    l.Allowed p t ↔ l.first p ≤ t ∧ t < l.first p + p.width := by
  cases xs with
  | cons d ds => exact (good h d ds).bounds t
  | nil =>
    let l := line h
    constructor
    · intro ok
      have lo := ok l.lo
      have hi := ok l.hi
      let x := l.shift + l.step * t
      change 0 < 0 + l.slope l.lo * x at lo
      change 0 < 0 + l.slope l.hi * x at hi
      have pos : 0 < x := (Int.mul_lt_mul_left l.up).mp (by omega)
      have := Int.mul_neg_of_neg_of_pos l.down pos
      omega
    · intro e
      have w : (sumPiece h []).width = 0 := rfl
      omega

private def value (h : Score) (xs : List Dir) (t : Int) :=
  (line h).atPoint (sumPiece h xs) (4 + 6 * t)

private theorem row_value (h : Score) (xs : List Dir) (t : Int) (i : I) :
    row (pattern h) (value h xs t) i = 6 * (sumGaps xs i : Int) := by
  unfold value Line.atPoint
  rw [row_add, row_mul, sum_lift, (signed_data h i).1, Int.zero_mul, Int.add_zero]

private def read (h : Score) (xs : List Dir) (t : Int) : Vec :=
  fun i => ((value h xs t i - 2 * ((pattern h).r[i.val]?.getD 0 : Int)) / 6).toNat

private theorem read_eq (h : Score) (xs : List Dir) (t : Int)
    (ok : (line h).Allowed (sumPiece h xs) t) (i : I) :
    2 * ((pattern h).seg (read h xs t) i : Int) = value h xs t i := by
  have pos := ok i
  rw [(scale h).1,(scale h).2] at pos
  change 0 < value h xs t i at pos
  have eq : value h xs t i % 6 = (2 * ((pattern h).r[i.val]?.getD 0 : Int)) % 6 := by
    have hu := div_six h xs i
    have hr := (signed_data h i).2.1
    unfold value Line.atPoint
    rw [Int.mul_add,← Int.mul_assoc _ 6,Int.mul_comm _ 6,Int.mul_assoc 6]
    omega
  have rr := residue h i
  unfold Pat.seg read
  omega

private theorem read_fits (h : Score) (xs : List Dir) (t : Int)
    (ok : (line h).Allowed (sumPiece h xs) t) :
    Fits (pattern h) (read h xs t) (sumGaps xs) := by
  intro i
  have e := row_doubled (pattern h) (read h xs t) i
  rw [funext (read_eq h xs t ok), row_value] at e
  omega

private theorem read_inj (h : Score) (xs : List Dir) (t u : Int)
    (ht : (line h).Allowed (sumPiece h xs) t)
    (hu : (line h).Allowed (sumPiece h xs) u)
    (eq : (pattern h).seg (read h xs t) = (pattern h).seg (read h xs u)) :
    t = u := by
  let l := line h
  have e := read_eq h xs t ht l.lo
  rw [eq,read_eq h xs u hu] at e
  unfold value Line.atPoint at e
  have ee : l.slope l.lo * (4+6*u) = l.slope l.lo * (4+6*t) := by
    exact Int.add_left_cancel e
  have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt l.up) ee
  omega

private theorem read_surjective (h : Score) (xs : List Dir) (q : Vec)
    (fit : Fits (pattern h) q (sumGaps xs)) :
    ∃ t, (line h).Allowed (sumPiece h xs) t ∧ read h xs t = q := by
  let p := pattern h
  let z := value h xs 0
  let u := fun i => (2 * (p.seg q i : Int) - z i) / 6
  have id (i : I) : 2 * (p.seg q i : Int) = z i + u i * 6 := by
    have hu := div_six h xs i
    have hr := (signed_data h i).2.1
    unfold u z value Line.atPoint p Pat.seg
    simp only [Int.mul_zero,Int.add_zero]
    omega
  have zero (i : I) : row p u i = 0 := by
    have e := row_doubled p q i
    rw [funext id, row_add, row_mul, fit i] at e
    have ez : row p z i = 6 * (sumGaps xs i : Int) := row_value h xs 0 i
    rw [ez] at e
    omega
  obtain ⟨t,kt⟩ := kernel h u zero
  have rep (i : I) : 2 * (p.seg q i : Int) = value h xs t i := by
    rw [id i, kt i]
    unfold z value Line.atPoint
    rw [Int.mul_zero,Int.add_zero,Int.mul_add,Int.mul_comm 6 t,Int.mul_assoc,Int.add_assoc]
  have ok : (line h).Allowed (sumPiece h xs) t := by
    intro i
    rw [(scale h).1,(scale h).2]
    change 0 < value h xs t i
    rw [← rep i]
    have := residue h i
    unfold p Pat.seg
    omega
  refine ⟨t,ok,?_⟩
  funext i
  have e := read_eq h xs t ok i
  rw [←rep i] at e
  unfold p Pat.seg at e
  omega

/-- The extension at a zero-based index of the admissible open interval. -/
def extension (h : Score) (xs : List Dir) (i : Nat) : Vec :=
  read h xs ((line h).first (sumPiece h xs) + i)

private theorem allowed_index (h : Score) (xs : List Dir) (i : Nat)
    (hi : i < xs.countP (fun d => d.val == h.val)) :
    (line h).Allowed (sumPiece h xs) ((line h).first (sumPiece h xs) + i) := by
  rw [← width_eq] at hi
  exact (bounds h xs _).mpr (by omega)

theorem extension_fits (h : Score) (xs : List Dir) (i : Nat)
    (hi : i < xs.countP (fun d => d.val == h.val)) :
    Fits (pattern h) (extension h xs i) (sumGaps xs) :=
  read_fits h xs _ (allowed_index h xs i hi)

theorem extension_inj (h : Score) (xs : List Dir) (i j : Nat)
    (hi : i < xs.countP (fun d => d.val == h.val))
    (hj : j < xs.countP (fun d => d.val == h.val))
    (eq : (pattern h).seg (extension h xs i) = (pattern h).seg (extension h xs j)) :
    i = j := by
  have := read_inj h xs _ _ (allowed_index h xs i hi) (allowed_index h xs j hj) eq
  omega

theorem extension_surjective (h : Score) (xs : List Dir) {q : Vec}
    (fit : Fits (pattern h) q (sumGaps xs)) :
    ∃ i : Nat, i < xs.countP (fun d => d.val == h.val) ∧ extension h xs i = q := by
  obtain ⟨t,ok,eq⟩ := read_surjective h xs q fit
  have := (bounds h xs t).mp ok
  let s := (line h).first (sumPiece h xs)
  refine ⟨(t - s).toNat,?_,?_⟩
  · rw [← width_eq]
    unfold s
    omega
  · have step : s + ((t - s).toNat : Int) = t := by unfold s; omega
    unfold extension
    exact (congrArg (read h xs) step).trans eq

#print axioms extension_fits
#print axioms extension_inj
#print axioms extension_surjective

end Six.Endpoints
