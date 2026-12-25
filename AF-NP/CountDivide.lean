import BinaryTime

/-!
Binary postprocessing of a count. Only the exponent of two is supplied
in unary. Long division by six keeps a remainder and a binary quotient,
then a shift divides by the power of two. Both operations round down.
-/
namespace Count
open TreeTime

private def odd (n : Nat) := decide (n % 2 = 1)

/-- Ordinary binary digits, least significant first, with no high zeroes. -/
def bits (n : Nat) : List Bool :=
  if n = 0 then [] else odd n :: bits (n / 2)
termination_by n
decreasing_by omega

@[simp] theorem bits_zero : bits 0 = [] := by rw [bits]; rfl

private def value : List Bool → Nat
  | [] => 0
  | b :: w => 2 * value w + b.toNat

private theorem value_bits (n : Nat) : value (bits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [bits]
    split
    · subst n; rfl
    · rw [value,ih (n/2) (by omega)]
      by_cases h : n % 2 = 1 <;> simp [odd,h] <;> omega

theorem bits_inj : Function.Injective bits := by
  intro n m h
  simpa only [value_bits] using congrArg value h

theorem bits_bound (n k : Nat) (lt : n < 2^k) : (bits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at lt; omega
    simp [this]
  | succ k ih =>
    rw [Nat.pow_succ] at lt
    rw [bits]
    split
    · simp
    · exact Nat.succ_le_succ (ih (n/2) (by omega))

theorem bits_lt (n : Nat) : n < 2^(bits n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [bits]
    split
    · subst n; decide
    · have h := ih (n/2) (by omega)
      rw [List.length_cons,Nat.pow_succ]
      omega

namespace Division

private def digits (n : Nat) := word (bits n)

private theorem shiftOne (n : Nat) : (digits n).snd = digits (n/2) := by
  by_cases z : n = 0
  · subst n; simp [digits,word]
  · unfold digits
    rw [bits,ite_eq_right z]
    rfl

-- A zero quotient has no digits. Suppress its first zero bit as well.
private theorem emit (n : Nat) :
    let d := D.pair (.bit (odd n)) (digits (n/2))
    (if d = .pair .nil .nil then .nil else d) = digits n := by
  by_cases z : n = 0
  · subst n; simp [digits,word,odd]
  by_cases small : n/2 = 0
  · have e : n = 1 := by omega
    subst n
    simp [digits,word,odd,bits]
  · have ne : digits (n/2) ≠ .nil := by
      unfold digits word
      rw [bits,ite_eq_right small]
      simp
    dsimp only
    rw [ite_eq_right (fun h => ne (D.pair.inj h).2)]
    unfold digits
    conv => rhs; rw [bits,ite_eq_right z]
    rfl

-- The state after reading the high digits representing n.
private def state (n : Nat) := D.pair (.num (n%6)) (digits (n/6))

private def input (n : Nat) := D.pair (.bit (odd n)) (state (n/2))

-- The incoming bit and the previous remainder address a fixed table.
private def entry (i : Bool × Fin 6) : D :=
  .pair (.num ((2*i.2.val + i.1.toNat) % 6)) (.bit (decide (3 ≤ i.2.val)))

private theorem table :
    P input (fun n => D.pair (.num (n%6)) (.bit (odd (n/6)))) := by
  let k := Key.bits.prod (Key.fin 6)
  let l := GraphSlots.cross GraphSlots.bits (Lift.Cover.fin 6)
  let i (n : Nat) : Bool × Fin 6 := (odd n,⟨n/2%6,by omega⟩)
  have index : P input (fun n => k (i n)) :=
    (P.arg input).fst.pair (P.arg input).snd.fst
  refine (P.lookup (fun _ => k) (fun _ => l) (fun _ => entry) i
    (P.const input _) index).cast ?_
  intro n
  have h : (3 ≤ n/2%6) ↔ n/6%2 = 1 := by omega
  have r : (2*(n/2%6) + (odd n).toNat) % 6 = n%6 := by
    by_cases b : n%2 = 1 <;> simp [odd,b] <;> omega
  simp only [entry,i,r,decide_eq_decide.mpr h]
  rfl

private theorem step : P input state := by
  have tail : P input (fun n => digits (n/6/2)) := by
    refine (P.arg input).snd.snd.cast ?_
    intro n
    change digits (n/2/6) = _
    rw [show n/2/6 = n/6/2 by omega]
  have next := table.snd.pair tail
  have out := (next.eq (P.const input (.pair .nil .nil))).cond (P.const input .nil) next
  refine table.fst.pair (out.cast ?_)
  intro n
  simp only [decide_eq_true_eq]
  exact emit (n/6)

private theorem state_bound (n : Nat) : (state n).size ≤ 4*(bits n).length + 13 := by
  have lt := Nat.lt_of_le_of_lt (Nat.div_le_self n 6) (bits_lt n)
  have len := bits_bound (n/6) _ lt
  have bound := (Binary.word_bounds (bits (n/6))).2
  simp only [state,D.size,D.num_size,digits]
  omega

-- Traverse the digits from the most significant end. An induction on
-- n proves the exact state and that clipping never changes the result.
private theorem scan (p : Prog) (ok : ∀ n, p.eval (input n) = state n)
    (cap : D) (n : Nat) (hc : 4*(bits n).length + 13 ≤ cap.size) :
    ((bits n).map D.bit).reverse.foldl
      (fun s i => D.clip cap (p.eval (.pair i s))) (state 0) = state n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · subst n; simp
    · rw [bits,ite_eq_right z,List.map_cons,List.reverse_cons,List.foldl_append]
      have small : 4*(bits (n/2)).length + 13 ≤ cap.size := by
        rw [bits,ite_eq_right z,List.length_cons] at hc
        omega
      rw [ih (n/2) (by omega) small,List.foldl_cons,List.foldl_nil]
      change D.clip cap (p.eval (input n)) = _
      rw [ok,D.clip_eq (Nat.le_trans (state_bound n) hc)]

private theorem six : P digits (fun n => digits (n/6)) := by
  have wordCode : P digits (fun n => D.list ((bits n).map D.bit)) := P.arg digits
  obtain ⟨r,hr⟩ := wordCode.reverse
  obtain ⟨p,hp⟩ := step
  obtain ⟨q,hq⟩ := P.const digits (state 0)
  obtain ⟨c,hc⟩ := P.const digits (D.num 5)
  refine ⟨.snd (.fold r q (.pair c (.pair .arg .arg)) (.comp p (.snd .arg))),fun n => ?_⟩
  simp only [Prog.eval,hr,hq,hc,D.items_list,D.snd]
  rw [scan p hp]
  · rfl
  · have := (Binary.word_bounds (bits n)).1
    simp only [D.size,D.num_size,digits]
    omega

private theorem shift (d n : Nat) (cap : D) (hc : (digits n).size ≤ cap.size) :
    (List.replicate d D.nil).foldl (fun (s : D) _ => D.clip cap s.snd) (digits n) =
      digits (n/2^d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have small : (digits n).snd.size ≤ cap.size :=
      Nat.le_trans (by cases digits n <;> simp <;> omega) hc
    rw [List.replicate_succ,List.foldl_cons,D.clip_eq small,shiftOne,
      Nat.pow_succ,Nat.mul_comm,← Nat.div_div_eq_div_mul]
    rw [shiftOne] at small
    exact ih _ small

end Division

/-- A single tree program works for every count and exponent. -/
theorem divide_time {X : Type} {e : X → D} {a d : X → Nat}
    (ha : P e (fun x => word (bits (a x)))) (hd : P e (fun x => D.num (d x))) :
    P e (fun x => word (bits (a x / (6 * 2^(d x))))) := by
  obtain ⟨p,hp⟩ := Division.six.pull a ha
  obtain ⟨q,hq⟩ := hd
  refine ⟨.fold q p p (.snd (.snd (.snd .arg))),fun x => ?_⟩
  simp only [Prog.eval,hp,hq,D.num,D.items_list,D.snd]
  rw [← Nat.div_div_eq_div_mul]
  exact Division.shift (d x) (a x / 6) _ (Nat.le_refl _)

#print axioms bits_inj
#print axioms bits_bound
#print axioms divide_time
end Count
