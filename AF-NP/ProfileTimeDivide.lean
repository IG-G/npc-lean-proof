import ProfileTimeArithmetic

/-! Division of canonical binary counts by powers of a fixed positive integer.
The remainder table is constant. The number of passes is a unary input. -/
namespace Count.Fixed
open TreeTime
variable {X : Type} {e : X → D}

def extend (n : Nat) (i : Bool) := 2*n+i.toNat

private theorem extend_bits (n : Nat) (i : Bool) :
    let t := D.pair (.bit i) (word (bits n))
    (if t = .pair .nil .nil then .nil else t) = word (bits (extend n i)) := by
  by_cases z : n = 0
  · subst n; cases i
    · simp [extend,word]
    · have h : bits 1 = [true] := by rw [bits]; simp; rfl
      simp [extend,h,word]
  have x : word (bits n) ≠ .nil := by unfold word; rw [bits,ite_eq_right z]; simp
  dsimp only
  rw [ite_eq_right (fun h => x (D.pair.inj h).2)]
  have he : extend n i ≠ 0 := by unfold extend; omega
  have ht : extend n i / 2 = n := by cases i <;> simp [extend] <;> omega
  have hv : decide (extend n i % 2 = 1) = i := by
    cases i <;> simp [extend] <;> omega
  conv => rhs; rw [bits,ite_eq_right he,ht]
  change _ = word (decide (extend n i % 2 = 1) :: bits n)
  rw [hv]; rfl

private theorem extend_time {n : X → Nat} {b : X → Bool}
    (hn : P e (fun x => word (bits (n x)))) (hb : P e (fun x => D.bit (b x))) :
    P e (fun x => word (bits (extend (n x) (b x)))) := by
  have t := hb.pair hn
  refine ((t.eq (P.const e (.pair .nil .nil))).cond (P.const e .nil) t).cast ?_
  intro x; simp only [decide_eq_true_eq]; exact extend_bits _ _

private def state (d n : Nat) := D.pair (.num (n%d)) (word (bits (n/d)))
private def carry (d r : Nat) (i : Bool) := decide (d ≤ extend r i)
private def entry (d : Nat) (p : Fin d × Bool) :=
  D.pair (.num (extend p.1.val p.2 % d)) (.bit (carry d p.1.val p.2))

private theorem update {d : Nat} (hd : 0 < d) {n : X → Nat} {i : X → Bool}
    (hs : P e (fun x => state d (n x))) (hi : P e (fun x => D.bit (i x))) :
    P e (fun x => state d (extend (n x) (i x))) := by
  let k := (Key.fin d).prod Key.bits
  let l := GraphSlots.cross (Lift.Cover.fin d) GraphSlots.bits
  let t (x : X) : Fin d × Bool := (⟨n x%d,Nat.mod_lt _ hd⟩,i x)
  have out := P.lookup (fun _ => k) (fun _ => l) (fun _ => entry d) t
    (P.const e (k.tab l.xs (entry d))) (hs.fst.pair hi)
  refine (out.fst.pair (extend_time (n := fun x => n x/d)
    (b := fun x => carry d (n x%d) (i x)) hs.snd out.snd)).cast ?_
  intro x
  have law : extend (n x) (i x) = d*(2*(n x/d)) + extend (n x%d) (i x) := by
    unfold extend
    rw [Nat.mul_left_comm d 2,← Nat.add_assoc,← Nat.mul_add,Nat.div_add_mod]
  have digit : extend (n x%d) (i x) / d = (carry d (n x%d) (i x)).toNat := by
    have le : extend (n x%d) (i x) < 2*d := by
      have := Nat.mod_lt (n x) hd
      cases i x <;> simp [extend] <;> omega
    by_cases v : d ≤ extend (n x%d) (i x)
    · have q : extend (n x%d) (i x) / d = 1 := Nat.div_eq_of_lt_le (by omega) le
      simp [q,carry,v]
    · rw [Nat.div_eq_of_lt (by omega)]; simp [carry,v]
  rw [state,law,Nat.mul_add_mod,Nat.mul_add_div hd,digit]; rfl

private theorem read (n : Nat) : (bits n).reverse.foldl extend 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · simp [z]
    · rw [bits,ite_eq_right z,List.reverse_cons,List.foldl_append,ih (n/2) (by omega)]
      change extend (n/2) (decide (n%2 = 1)) = n
      by_cases p : n%2 = 1 <;> simp [extend,p] <;> omega

private theorem small (l : List Bool) : l.foldl extend 0 < 2^l.length := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = v
  induction v with
  | nil => decide
  | cons i l ih =>
    rw [List.reverse_cons,List.foldl_append,List.length_append,List.length_singleton,
      Nat.pow_succ,List.foldl_cons,List.foldl_nil]
    rw [extend]
    have le : i.toNat ≤ 1 := by cases i <;> decide
    omega

theorem divisor {d : Nat} (hd : 0 < d) {n : X → Nat}
    (h : P e (fun x => word (bits (n x)))) :
    P e (fun x => word (bits (n x / d))) := by
  have hw : P e (fun x => D.list ((bits (n x)).map D.bit)) := h
  have s := Binary.trace (fun x => (bits (n x)).reverse) D.bit (state d)
    (fun _ => 0) (fun _ => extend)
    (hw.reverse.cast (fun x => by rw [List.map_reverse])) (P.const e (state d 0))
    ((P.const e (.num d)).pair (h.pair h)) (by
      intro x l le
      rw [List.length_reverse] at le
      have := Nat.mod_lt (l.foldl extend 0) hd
      have := bits_bound _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ d) (small l))
      have := (Binary.word_bounds (bits (l.foldl extend 0 / d))).2
      have := (Binary.word_bounds (bits (n x))).1
      simp only [state,D.size,D.num_size]
      omega)
    (fun _ _ i s _ hi hs => update hd (n := s) (i := i) hs hi)
  exact s.snd.cast (fun x => by rw [read]; rfl)

theorem power {d : Nat} (hd : 0 < d) {n k : X → Nat}
    (h : P e (fun x => word (bits (n x)))) (hk : P e (fun x => D.num (k x))) :
    P e (fun x => word (bits (n x / d^(k x)))) := by
  let step (q : Nat) (_ : D) := q/d
  have law (l : List D) (a : Nat) : l.foldl step a = a / d^l.length := by
    induction l generalizing a with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm,← Nat.div_div_eq_div_mul]
  refine (Binary.trace (fun x => List.replicate (k x) D.nil) id (fun a => word (bits a))
    n (fun _ => step) ?_ h (h.pair h) ?_ ?_).cast ?_
  · simpa only [D.num,List.map_id] using hk
  · intro x l _
    rw [law,D.size]
    have := bits_bound _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self (n x) (d^l.length))
      (bits_lt (n x)))
    have := (Binary.word_bounds (bits (n x / d^l.length))).2
    have := (Binary.word_bounds (bits (n x))).1
    omega
  · intro Y _ _ _ a _ _ hs; exact divisor hd (n := a) hs
  · intro x; rw [law,List.length_replicate]

#print axioms power
end Count.Fixed
