import BilinearTable

/-! Gap formula and strict separation for the adjacent-pair construction.
The zero polynomial uses the fifth gap vector once. -/
namespace Bilinear

def vec (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Vec
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | 6 => x6
  | _ => x7

def va := vec 3 1 9 4 6 5 6 2
def vb := vec 2 2 8 2 5 4 5 2
def vc := vec 4 2 12 4 8 6 8 4
def vd := vec 2 1 7 2 5 4 4 2
def vk := vec 2 1 8 3 5 4 5 2

def gaps (a b c d k : Nat) : Vec := fun i =>
  a * va i + b * vb i + c * vc i + d * vd i + k * vk i

theorem eight (P : I → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro ⟨i,hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | _+8 => omega

theorem gaps_pos {a b c d k : Nat} (h : 0 < a+b+c+d+k) :
    ∀ i : I, 0 < gaps a b c d k i := by
  apply eight
  all_goals simp only [gaps,va,vb,vc,vd,vk,vec] <;> omega

theorem gaps_sum (a b c d k : Nat) :
    (List.ofFn (gaps a b c d k)).sum = 36*a+30*b+48*c+27*d+30*k := by
  have e : List.ofFn (gaps a b c d k) =
      [gaps a b c d k 0, gaps a b c d k 1, gaps a b c d k 2, gaps a b c d k 3,
       gaps a b c d k 4, gaps a b c d k 5, gaps a b c d k 6, gaps a b c d k 7] := rfl
  rw [e]
  simp only [List.sum_cons,List.sum_nil,gaps,va,vb,vc,vd,vk,vec]
  omega

/-! A separation certificate gives a linear functional nonpositive on all
five gap directions and strictly positive on every admissible length
vector for the specified pattern. -/
namespace Separation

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
            y[7]?.getD 0 * v 7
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

private def valid (c : Pat × List Int) : Bool :=
  let v := through c.1 c.2
  let w := dot c.2
  decide (0 < v.eval (bias c.1)) &&
  ([0,1,2,3,4,5,6,7] : List I).all (fun i => decide (0 ≤ v.eval (basis i))) &&
  [va,vb,vc,vd,vk].all (fun z => decide (w.eval z ≤ 0))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem certificates : cuts.all valid = true := by decide +kernel

private theorem lin_nonnegative (L : Lin)
    (h : ∀ i, 0 ≤ L.eval (basis i)) (q : Vec) : 0 ≤ L.eval q := by
  have e : q =
      plus (times (q 0) (basis 0)) (
      plus (times (q 1) (basis 1)) (
      plus (times (q 2) (basis 2)) (
      plus (times (q 3) (basis 3)) (
      plus (times (q 4) (basis 4)) (
      plus (times (q 5) (basis 5)) (
      plus (times (q 6) (basis 6)) (times (q 7) (basis 7)))))))) := by
    funext i
    revert i
    apply eight
    all_goals simp [plus,times,basis]
  rw [e]
  simp only [Lin.plus_eq, Lin.times_eq]
  repeat' apply Int.add_nonneg
  all_goals exact Int.mul_nonneg (by omega) (h _)

private theorem lin_nonpositive (L : Lin)
    (h : ∀ z ∈ [va,vb,vc,vd,vk], L.eval z ≤ 0)
    (a b c d k : Nat) : L.eval (gaps a b c d k) ≤ 0 := by
  have e : gaps a b c d k =
      plus (plus (plus (plus (times a va) (times b vb)) (times c vc))
        (times d vd)) (times k vk) := rfl
  rw [e]
  simp only [Lin.plus_eq, Lin.times_eq]
  repeat' apply Int.add_nonpos
  all_goals exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (h _ (by simp))

theorem excluded {p : Pat} {q : Vec} {a b c d k : Nat}
    (member : p ∈ eliminated) (fit : Fits p q (gaps a b c d k)) : False := by
  obtain ⟨⟨p',y⟩,h,rfl⟩ := List.mem_map.mp member
  have ok := List.all_eq_true.mp certificates _ h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have pos : 0 < (through p' y).eval (p'.seg q) := by
    have e : p'.seg q = plus (bias p') (times 3 q) := rfl
    rw [e, Lin.plus_eq, Lin.times_eq]
    have hn : ∀ i, 0 ≤ (through p' y).eval (basis i) := by
      apply eight
      all_goals apply ok.1.2; simp
    have nn := lin_nonnegative _ hn q
    have strict : 0 < (through p' y).eval (bias p') := ok.1.1
    omega
  have eq : lengths p' (p'.seg q) = times 3 (gaps a b c d k) := funext fit
  change 0 < (dot y).eval (lengths p' (p'.seg q)) at pos
  rw [eq, Lin.times_eq] at pos
  have neg := lin_nonpositive (dot y) ok.2 a b c d k
  omega

end Separation

#print axioms gaps_sum
#print axioms Separation.excluded
end Bilinear
