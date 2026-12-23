import SixEndpoints

/-! Represent an arbitrary integral combination of the eleven rows by
a list with repetitions. The first six multiplicities are the desired
scores. The remaining five are invisible to the count. -/
namespace Six.Endpoints

def sumGaps : List Dir → Vec
  | [] => fun _ => 0
  | d :: xs => fun i => direction d i + sumGaps xs i

private theorem sum_append (xs ys : List Dir) (i : I) :
    sumGaps (xs ++ ys) i = sumGaps xs i + sumGaps ys i := by
  induction xs with
  | nil => simp [sumGaps]
  | cons d xs ih => simp only [List.cons_append,sumGaps,ih,Nat.add_assoc]

private theorem sum_repeat (n : Nat) (d : Dir) (i : I) :
    sumGaps (List.replicate n d) i = n * direction d i := by
  induction n with
  | zero => simp [sumGaps]
  | succ n ih =>
    simp only [List.replicate_succ,sumGaps,ih,Nat.succ_mul]
    rw [Nat.add_comm]

def request (a b c d e f k l m n o : Nat) : List Dir :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2 ++
  List.replicate d 3 ++ List.replicate e 4 ++ List.replicate f 5 ++
  List.replicate k 6 ++ List.replicate l 7 ++ List.replicate m 8 ++
  List.replicate n 9 ++ List.replicate o 10

theorem request_gaps (a b c d e f k l m n o : Nat) :
    sumGaps (request a b c d e f k l m n o) = gaps a b c d e f k l m n o := by
  funext i
  simp only [request,sum_append,sum_repeat]
  rfl

theorem request_count (a b c d e f k l m n o : Nat) (h : Score) :
    (request a b c d e f k l m n o).countP (fun d => d.val == h.val) =
      [a,b,c,d,e,f][h.val]?.getD 0 := by
  simp only [request,List.countP_append,List.countP_replicate]
  rcases (by decide : ∀ i : Score,
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) h with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact Nat.zero_add b
  · exact Nat.zero_add c
  · exact Nat.zero_add d
  · exact Nat.zero_add e
  · exact Nat.zero_add f

#print axioms request_gaps
#print axioms request_count
end Six.Endpoints
