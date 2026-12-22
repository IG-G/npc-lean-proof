import ProfileTimeBinary
import ComparePair

/-! Dense word input. Each coefficient gets its own binary frame,
including zero (an empty payload and one delimiter bit). Reading from
the right recovers the coefficients from highest index to lowest.
Prepending each recovered coefficient restores the input order. -/
namespace Count.Profile.Digits
open TreeTime TapeBridge

private def packed : List Nat → Bits
  | [] => []
  | q :: qs => frame (bits q) (packed qs)

def denseWord (Q : List Nat) : Bits := packed Q.reverse

private theorem packed_length (Q : List Nat) :
    (packed Q).length = (Q.map (fun q => 2 * (bits q).length + 1)).sum := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    simp only [packed,frame,List.length_append,List.length_reverse,List.length_cons,
      List.length_replicate,List.map_cons,List.sum_cons,ih]
    omega

theorem denseWord_length (Q : List Nat) :
    (denseWord Q).length = (Q.map (fun q => 2 * (bits q).length + 1)).sum := by
  rw [denseWord,packed_length,List.map_reverse,List.sum_reverse]

theorem denseWord_bounds (Q : List Nat) :
    binaryLength Q ≤ (denseWord Q).length ∧ (denseWord Q).length ≤ 3 * binaryLength Q := by
  rw [denseWord_length,binaryLength]
  induction Q with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons q Q ih =>
    have h := bits_bound q (q.log2 + 1) Nat.lt_log2_self
    have low : q.log2 ≤ (bits q).length := by
      by_cases z : q = 0
      · subst q; exact Nat.zero_le _
      exact Nat.le_of_lt ((Nat.log2_lt z).mpr (bits_lt q))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem longer (q : Nat) (Q : List Nat) :
    (packed Q).length < (packed (q :: Q)).length := by
  simp only [packed_length,List.map_cons,List.sum_cons]
  omega

private theorem packed_inj : Function.Injective packed := by
  intro Q
  induction Q with
  | nil =>
    rintro (_ | ⟨q,Q⟩) eq
    · rfl
    · have h := longer q Q
      rw [← eq] at h
      exact False.elim (Nat.not_lt_zero _ h)
  | cons q Q ih =>
    rintro (_ | ⟨r,R⟩) eq
    · have h := longer q Q
      rw [eq] at h
      exact False.elim (Nat.not_lt_zero _ h)
    · have he := congrArg Compare.splitWord eq
      rw [packed,packed,Compare.split_frame,Compare.split_frame] at he
      obtain ⟨a,b⟩ := Prod.mk.inj he
      rw [bits_inj a,ih b]

theorem denseWord_inj : Function.Injective denseWord := by
  intro Q R h
  have eq : Q.reverse = R.reverse := packed_inj h
  simpa only [List.reverse_reverse] using congrArg List.reverse eq

private abbrev Reader := List Nat × List Nat

private def state (s : Reader) : TreeTime.D := .pair (word (packed s.1)) (denseCode s.2)

private def pop : Reader → Bool → Reader
  | ([],a), _ => ([],a)
  | (q :: Q,a), _ => (Q,q :: a)

private theorem done (Q a : List Nat) (l : Bits) (h : (packed Q).length ≤ l.length) :
    l.foldl pop (Q,a) = ([],Q.reverse ++ a) := by
  induction Q generalizing l a with
  | nil =>
    induction l with
    | nil => rfl
    | cons b l ih => exact ih (Nat.zero_le _)
  | cons q Q ih =>
    have lt := longer q Q
    cases l with
    | nil => simp only [List.length_nil] at h; omega
    | cons b l =>
      simp only [List.length_cons] at h
      simp only [List.foldl_cons,pop,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih _ l (by omega)

/-- Removing one frame releases enough space to store its payload as
a new list entry. In particular the initial tree bounds every state. -/
private theorem smaller (s : Reader) (b : Bool) : (state (pop s b)).size ≤ (state s).size := by
  rcases s with ⟨_ | ⟨q,Q⟩,a⟩
  · exact Nat.le_refl _
  · let w := (bits q).reverse ++ (false :: List.replicate (bits q).length true)
    have len : w.length = 2 * (bits q).length + 1 := by
      simp only [w,List.length_append,List.length_cons,List.length_replicate,List.length_reverse]
      omega
    have eq : (word (packed (q :: Q))).size + 1 = (word (packed Q)).size + (word w).size := by
      simp only [packed,word,frame,List.map_append,w]
      exact TreeTime.D.size_append _ _
    have h := (Binary.word_bounds w).1
    rw [len] at h
    have := (Binary.word_bounds (bits q)).2
    change (TreeTime.D.pair (word (packed Q)) (.pair (word (bits q)) (denseCode a))).size ≤
      (TreeTime.D.pair (word (packed (q :: Q))) (denseCode a)).size
    simp only [TreeTime.D.size]
    omega

private theorem bounded (s : Reader) (l : Bits) :
    (state (l.foldl pop s)).size ≤ (state s).size := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons b l ih => exact Nat.le_trans (ih _) (smaller s b)

private theorem nonempty (q : Nat) (Q : List Nat) : word (packed (q :: Q)) ≠ .nil := by
  intro eq
  have h := (Binary.word_bounds (packed (q :: Q))).1
  rw [eq,TreeTime.D.size] at h
  have := longer q Q
  omega

private theorem pop_time {X : Type} {e : X → TreeTime.D} (s : X → Reader) (b : X → Bool)
    (h : P e (fun x => state (s x))) : P e (fun x => state (pop (s x) (b x))) := by
  have split := Compare.split_time.pull (fun x => packed (s x).1) h.fst
  refine ((h.fst.eq (P.const e .nil)).cond h (split.snd.pair (split.fst.pair h.snd))).cast ?_
  intro x
  rcases s x with ⟨_ | ⟨q,Q⟩,a⟩
  · rfl
  · simp only [state,TreeTime.D.fst,TreeTime.D.snd,decide_eq_true_eq,nonempty,ite_false]
    rw [packed,Compare.split_frame]
    rfl

theorem input_time : P (fun Q => word (denseWord Q)) denseCode := by
  let src (Q) := word (denseWord Q)
  let init (Q : List Nat) : Reader := (Q.reverse,[])
  have cap : P src (fun Q => state (init Q)) := (P.arg src).pair (P.const src .nil)
  have read := Binary.trace denseWord TreeTime.D.bit state init (fun _ => pop) (P.arg src)
    cap cap (fun _ l _ => bounded _ l) (fun _ _ b s _ _ hs => pop_time s b hs)
  refine read.snd.cast ?_
  intro Q
  unfold init
  rw [done Q.reverse [] (denseWord Q) (Nat.le_refl _),List.reverse_reverse,List.append_nil]
  rfl

#print axioms denseWord_length
#print axioms denseWord_bounds
#print axioms denseWord_inj
#print axioms input_time
end Count.Profile.Digits
