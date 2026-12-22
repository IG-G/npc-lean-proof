import ProfileComplete
import CountWords
import CountDivide

/-! Unary arithmetic for the compiler and canonical binary output. -/
namespace Count
open TreeTime

variable {X : Type} {e : X → D} {a b : X → Nat}

theorem minus (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (a x - b x)) := Binary.num_sub h k

theorem half (h : P e (fun x => D.num (a x))) :
    P e (fun x => D.num (a x / 2)) := (Binary.half h).fst

private def oddBit (n : Nat) := decide (n % 2 = 1)

private def emit (s : Nat × List Bool) (_ : D) : Nat × List Bool :=
  if s.1 = 0 then s else (s.1/2, oddBit s.1 :: s.2)

private def weight (s : Nat × List Bool) := 2*s.1 + s.2.length

private theorem emit_bound (s : Nat × List Bool) (l : List D) :
    weight (l.foldl emit s) ≤ weight s := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [List.foldl_cons]
    refine Nat.le_trans (ih _) ?_
    unfold emit
    split
    · exact Nat.le_refl _
    · simp only [weight,List.length_cons]; omega

private theorem emit_all (n m : Nat) (w : List Bool) (le : n ≤ m) :
    (List.replicate m D.nil).foldl emit (n,w) = (0,(bits n).reverse ++ w) := by
  induction n using Nat.strongRecOn generalizing m w with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      clear le ih
      rw [bits_zero,List.reverse_nil]
      simp only [List.nil_append]
      induction m with
      | zero => rfl
      | succ m hm =>
        rw [List.replicate_succ,List.foldl_cons]
        exact hm
    · cases m with
      | zero => omega
      | succ m =>
        rw [List.replicate_succ,List.foldl_cons,bits]
        simp only [emit,zero,↓reduceIte,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
        exact ih (n/2) (by omega) m (oddBit n :: w) (by omega)

private def emitCode (s : Nat × List Bool) := D.pair (.num s.1) (word s.2)

theorem bits_time (n : X → Nat) (h : P e (fun x => D.num (n x))) :
    P e (fun x => word (bits (n x))) := by
  have two := plus h h
  have four := plus two two
  have got : P e (fun x => emitCode
      ((List.replicate (n x) D.nil).foldl emit (n x,[]))) := by
    refine Binary.trace (fun x => List.replicate (n x) D.nil) id emitCode (fun x => (n x,[]))
      (fun _ => emit) ?_ (h.pair (P.const e (word []))) (h.pair four) ?_ ?_
    · simpa only [D.num,List.map_id] using h
    · intro x l _
      have bound := emit_bound (n x,[]) l
      have := (Binary.word_bounds (l.foldl emit (n x,[])).2).2
      simp only [weight,List.length_nil,emitCode,D.size,D.num_size] at bound ⊢
      omega
    · intro Y r u i s _ _ hs
      have rem : P u (fun y => D.num (s y).1) := hs.fst
      have next := Binary.half rem
      refine (rem.isZero.cond hs (next.fst.pair
        (next.snd.pair hs.snd))).cast ?_
      intro y
      by_cases zero : (s y).1 = 0 <;> simp only [emit,zero,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte] <;> rfl
  have q : P e (fun x => D.list ((bits (n x)).reverse.map D.bit)) :=
    got.snd.cast (fun x => by rw [emit_all _ _ _ (Nat.le_refl _),List.append_nil]; rfl)
  exact q.reverse.cast (fun x => by simp [← List.map_reverse,word])


end Count
