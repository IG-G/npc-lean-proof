import SixTable

/-! The eleven integral directions of the twelve-marker construction. -/
namespace Six

def vec (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Nat) : Vec
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | 6 => x6
  | 7 => x7
  | 8 => x8
  | 9 => x9
  | 10 => x10
  | _ => x11

def va := vec 25 14 16 9 25 15 24 6 30 22 16 5
def vb := vec 25 16 19 11 25 16 24 4 32 24 18 2
def vc := vec 22 13 17 9 21 14 20 4 28 20 16 2
def vd := vec 20 12 14 8 20 12 20 4 24 18 12 4
def ve := vec 17 12 13 7 19 12 18 2 22 18 14 2
def vf := vec 15 11 12 6 16 10 16 2 20 16 12 2
def vk := vec 24 14 17 9 24 15 24 4 30 23 16 4
def vl := vec 26 17 20 11 27 17 26 4 34 26 20 3
def vm := vec 50 33 37 20 53 32 52 8 64 50 38 7
def vn := vec 40 27 30 16 43 27 42 6 52 41 30 6
def vo := vec 57 36 41 22 59 36 58 10 72 55 40 9

def gaps (a b c d e f k l m n o : Nat) : Vec := fun i =>
  a * va i + b * vb i + c * vc i + d * vd i + e * ve i + f * vf i +
  k * vk i + l * vl i + m * vm i + n * vn i + o * vo i

theorem twelve (P : I → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) : ∀ i, P i := by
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
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | _+12 => omega

theorem gaps_pos {a b c d e f k l m n o : Nat} (h : 0 < a+b+c+d+e+f+k+l+m+n+o) :
    ∀ i : I, 0 < gaps a b c d e f k l m n o i := by
  apply twelve
  all_goals simp only [gaps,va,vb,vc,vd,ve,vf,vk,vl,vm,vn,vo,vec] <;> omega

theorem gaps_sum (a b c d e f k l m n o : Nat) :
    (List.ofFn (gaps a b c d e f k l m n o)).sum =
      207*a+216*b+186*c+168*d+156*e+138*f+204*k+231*l+444*m+360*n+495*o := by
  let g := gaps a b c d e f k l m n o
  have eq : List.ofFn g = [g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8,g 9,g 10,g 11] := rfl
  rw [eq]
  simp only [List.sum_cons,List.sum_nil,g,gaps,va,vb,vc,vd,ve,vf,vk,vl,vm,vn,vo,vec]
  omega

#print axioms gaps_sum
end Six
