import NatTime
import ListTime

/-!
Arithmetic on unary numbers in the uniform program model: sum, product,
fixed powers, truncated difference and comparison. Each statement is a
`P` statement, so each operation is carried out by one fixed program on
every input, and its running time is polynomial by `Prog.polynomial`.
The sum and the product follow `Count.plus` and `Count.times`, which sit
much higher in the import graph.
-/
namespace TreeTime
namespace P
variable {X : Type} {e : X → D} {a b : X → Nat}

theorem add (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (a x + b x)) := by
  unfold D.num at h k ⊢
  exact (h.append k).cast (fun _ => by rw [List.replicate_append_replicate])

theorem mul (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (a x * b x)) := by
  let m (x : X) := List.replicate (b x) D.nil
  have eq (n : Nat) (x : X) :
      (List.replicate n (m x)).flatten = List.replicate (n * b x) D.nil := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm]
      exact List.replicate_append_replicate
  let l (x : X) := List.replicate (a x) D.nil
  have rows := P.map l (fun _ => id) (fun x _ => D.list (m x))
    (h.cast (fun x => by simp [l, D.num])) (fun r _ _ hr _ => k.pull r hr)
  have out := P.flatten (l := fun x => (l x).map (fun _ => m x))
    (e := e) (by simp only [List.map_map]; exact rows)
  exact out.cast (fun x => by simp only [l, List.map_replicate, eq, D.num])

/-- A constant multiple. -/
theorem scale (c : Nat) (h : P e (fun x => D.num (a x))) :
    P e (fun x => D.num (c * a x)) :=
  mul (const e (D.num c)) h

/-- A fixed power: the exponent is part of the program, not of the input. -/
theorem pow (s : Nat) (h : P e (fun x => D.num (a x))) :
    P e (fun x => D.num (a x ^ s)) := by
  induction s with
  | zero => exact (const e (D.num 1)).cast (fun _ => by rw [Nat.pow_zero])
  | succ s ih => exact (mul ih h).cast (fun _ => by rw [Nat.pow_succ])

private theorem down (x : Nat) (j : Nat) :
    ((List.replicate j D.nil).foldl
      (fun (s : Fin (x + 1)) _ => (⟨s.val - 1, by omega⟩ : Fin (x + 1)))
      ⟨x, by omega⟩).val = x - j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [ih]
    omega

/-- Truncated difference. The state of the loop is a number below `a + 1`,
so every intermediate state is bounded by the first argument. -/
theorem sub (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (a x - b x)) := by
  refine (P.fold (A := fun _ => D) (S := fun x => Fin (a x + 1))
    (fun x => List.replicate (b x) D.nil) (fun _ => id)
    (fun _ s => D.num s.val) (fun x => ⟨a x, by omega⟩)
    (fun x s _ => ⟨s.val - 1, by omega⟩) ?_ h h ?_ ?_).cast ?_
  · exact k.cast (fun x => by simp [D.num])
  · intro x s
    simp only [D.num_size]
    have := s.isLt
    omega
  · intro Y r u i s hu hi hs
    exact hs.pred
  · intro x
    exact congrArg D.num (down (a x) (b x))

/-- Comparison of two computed numbers. -/
theorem le (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.bit (decide (a x ≤ b x))) :=
  (sub h k).isZero.cast (fun x => by
    by_cases w : a x ≤ b x
    · simp [w, Nat.sub_eq_zero_of_le w]
    · have : a x - b x ≠ 0 := by omega
      simp [w, this])

#print axioms add
#print axioms mul
#print axioms pow
#print axioms sub
#print axioms le
end P
end TreeTime
