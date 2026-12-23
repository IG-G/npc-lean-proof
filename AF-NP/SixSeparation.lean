import SixGaps
import SixLookup

namespace Six

/-! A separation certificate gives a linear functional nonpositive on all
eleven gap directions and strictly positive on every admissible length
vector for the specified pattern. -/
namespace Separation

set_option maxHeartbeats 1500000

private def plus (v w : Vec) : Vec := fun i => v i + w i
private def times (n : Nat) (v : Vec) : Vec := fun i => n * v i

private structure Lin where
  eval : Vec → Int
  plus_eq (v w : Vec) : eval (plus v w) = eval v + eval w
  times_eq (n : Nat) (v : Vec) : eval (times n v) = n * eval v

private def dot (y : List Int) : Lin where
  eval v := y[0]?.getD 0 * v 0 +
            y[1]?.getD 0 * v 1 +
            y[2]?.getD 0 * v 2 +
            y[3]?.getD 0 * v 3 +
            y[4]?.getD 0 * v 4 +
            y[5]?.getD 0 * v 5 +
            y[6]?.getD 0 * v 6 +
            y[7]?.getD 0 * v 7 +
            y[8]?.getD 0 * v 8 +
            y[9]?.getD 0 * v 9 +
            y[10]?.getD 0 * v 10 +
            y[11]?.getD 0 * v 11
  plus_eq v w := by
    simp only [plus,Int.natCast_add,Int.mul_add]
    ac_rfl
  times_eq n v := by
    simp only [times,Int.natCast_mul,Int.mul_add,Int.mul_left_comm]

private def lengths (p : Pat) (v : Vec) : Vec :=
  fun i => cost v (p.rows[i.val]?.getD [])

private theorem cost_plus (v w : Vec) (l : List Nat) :
    cost (plus v w) l = cost v l + cost w l := by
  induction l with
  | nil => simp [cost]
  | cons _ _ ih =>
    simp only [cost,List.map_cons,List.sum_cons,plus] at *
    rw [ih]
    ac_rfl

private theorem cost_times (n : Nat) (v : Vec) (l : List Nat) :
    cost (times n v) l = n * cost v l := by
  induction l with
  | nil => simp [cost]
  | cons _ _ ih =>
    simp only [cost,List.map_cons,List.sum_cons,times] at *
    rw [ih, Nat.mul_add]

private def through (p : Pat) (y : List Int) : Lin where
  eval v := (dot y).eval (lengths p v)
  plus_eq v w := by
    have e : lengths p (plus v w) = plus (lengths p v) (lengths p w) := by
      funext i
      exact cost_plus _ _ _
    rw [e, Lin.plus_eq]
  times_eq n v := by
    have e : lengths p (times n v) = times n (lengths p v) := by
      funext i
      exact cost_times _ _ _
    rw [e, Lin.times_eq]

private def basis (i : I) : Vec := fun j => if i = j then 1 else 0
private def bias (p : Pat) : Vec := fun i => p.r[i.val]?.getD 0

def valid (p : Pat) (y : List Int) : Bool :=
  let v := through p y
  let w := dot y
  decide (0 < v.eval (bias p)) &&
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List I).all (fun i => decide (0 ≤ v.eval (basis i))) &&
  [va,vb,vc,vd,ve,vf,vk,vl,vm,vn,vo].all (fun z => decide (w.eval z ≤ 0))

private theorem lin_nonnegative (L : Lin)
    (h : ∀ i, 0 ≤ L.eval (basis i)) (q : Vec) : 0 ≤ L.eval q := by
  have e : q =
      plus (times (q 0) (basis 0)) (
      plus (times (q 1) (basis 1)) (
      plus (times (q 2) (basis 2)) (
      plus (times (q 3) (basis 3)) (
      plus (times (q 4) (basis 4)) (
      plus (times (q 5) (basis 5)) (
      plus (times (q 6) (basis 6)) (
      plus (times (q 7) (basis 7)) (
      plus (times (q 8) (basis 8)) (
      plus (times (q 9) (basis 9)) (
      plus (times (q 10) (basis 10)) (times (q 11) (basis 11)))))))))))) := by
    funext i
    revert i
    apply twelve
    all_goals simp [plus,times,basis]
  rw [e]
  simp only [Lin.plus_eq, Lin.times_eq]
  repeat' apply Int.add_nonneg
  all_goals exact Int.mul_nonneg (by omega) (h _)

private theorem lin_nonpositive (L : Lin)
    (h : ∀ z ∈ [va,vb,vc,vd,ve,vf,vk,vl,vm,vn,vo], L.eval z ≤ 0)
    (a b c d e f k l m n o : Nat) : L.eval (gaps a b c d e f k l m n o) ≤ 0 := by
  have eq : gaps a b c d e f k l m n o =
      plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (times a va) (times b vb))
        (times c vc)) (times d vd)) (times e ve)) (times f vf))
        (times k vk)) (times l vl)) (times m vm)) (times n vn))
        (times o vo) := rfl
  rw [eq]
  simp only [Lin.plus_eq, Lin.times_eq]
  repeat' apply Int.add_nonpos
  all_goals exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (h _ (by simp))

/-- Every passing row excludes its entire diagram on the cone of
eleven directions, independently of the size of the parameters. -/
theorem excluded {p : Pat} {q : Vec} {a b c d e f k l m n o : Nat}
    {y : List Int} (ok : valid p y = true)
    (fit : Fits p q (gaps a b c d e f k l m n o)) : False := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have pos : 0 < (through p y).eval (p.seg q) := by
    have e : p.seg q = plus (bias p) (times 3 q) := rfl
    rw [e, Lin.plus_eq, Lin.times_eq]
    have hn : ∀ i, 0 ≤ (through p y).eval (basis i) := by
      apply twelve
      all_goals apply ok.1.2; simp
    have nn := lin_nonnegative _ hn q
    have strict : 0 < (through p y).eval (bias p) := ok.1.1
    omega
  have eq : lengths p (p.seg q) = times 3 (gaps a b c d e f k l m n o) := funext fit
  change 0 < (dot y).eval (lengths p (p.seg q)) at pos
  rw [eq, Lin.times_eq] at pos
  have neg := lin_nonpositive (dot y) ok.2 a b c d e f k l m n o
  omega

end Separation

theorem surviving {p : Pat} {q : Vec} {a b c d e f k l m n o : Nat}
    (hs : Directory.check Separation.valid Directory.data = true)
    (hp : p ∈ fullTable) (fit : Fits p q (gaps a b c d e f k l m n o)) : p ∈ table := by
  rcases List.mem_append.mp hp with ht|hc
  · exact ht
  obtain ⟨⟨p',y⟩,h,rfl⟩ := List.mem_map.mp hc
  exact False.elim (Separation.excluded (Directory.of_check _ hs _ _ h) fit)

#print axioms Separation.excluded
#print axioms surviving
end Six
