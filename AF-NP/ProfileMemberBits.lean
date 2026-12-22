import ProfileMemberTickets

/-! Canonical unsigned binary words and a comparison that never expands the
represented numbers. A ticket below a binary bound contributes that bound
to the multiplicity. -/
namespace Count.Profile.Member
open TreeTime TapeBridge
open scoped Classical

private def high (w : Bits) : Prop := w.reverse.head? = some true

private theorem high_cons (b : Bool) (w : Bits) (h : w ≠ []) : high (b::w) ↔ high w := by
  have ne : w.reverse ≠ [] := by simpa
  unfold high
  rw [List.reverse_cons]
  cases hrev : w.reverse with
  | nil => exact (ne hrev).elim
  | cons _ _ => rfl

private theorem cons_bits (b : Bool) (n : Nat) (nz : n ≠ 0 ∨ b = true) :
    bits (2*n+b.toNat) = b :: bits n := by
  rw [bits,ite_eq_right (by cases b <;> simp_all <;> omega)]
  rw [show (2*n+b.toNat)/2 = n by cases b <;> simp <;> omega]
  change decide ((2*n+b.toNat)%2 = 1) :: bits n = _
  cases b <;> simp

private theorem bits_high (n : Nat) : bits n = [] ∨ high (bits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h]
    right
    rw [bits,ite_eq_right h]
    rcases ih (n/2) (by omega) with empty | hh
    · have eq := bits_inj (empty.trans bits_zero.symm)
      rw [empty,show n = 1 by omega]
      rfl
    · exact (high_cons _ _ (by intro eq; simp [eq,high] at hh)).mpr hh

theorem bits_range (w : Bits) :
    (∃ n, bits n = w) ↔ w = [] ∨ w.reverse.head? = some true := by
  constructor
  · rintro ⟨n,rfl⟩
    exact bits_high n
  · induction w with
    | nil => exact fun _ => ⟨0,bits_zero⟩
    | cons b w ih =>
      rintro (eq|hh)
      · contradiction
      by_cases hw : w = []
      · subst w
        have : b = true := by simpa using hh
        exact ⟨_,(cons_bits b 0 (.inr this)).trans (by rw [bits_zero])⟩
      obtain ⟨n,rfl⟩ := ih (.inr ((high_cons b w hw).mp hh))
      exact ⟨_,cons_bits b n (.inl (by rintro rfl; exact hw bits_zero))⟩

def Code.number : Code Nat where
  put := bits
  inj := bits_inj
  valid := by
    have d := P.reverse (xs := fun w : Bits => w.map D.bit) (P.arg word)
    refine ((Test.same (P.arg word) (P.const word (word []))).or
      (Test.eq d.fst (P.const word (D.bit true)))).congr ?_
    intro w
    rw [bits_range,← List.map_reverse]
    cases w.reverse with
    | nil => simp
    | cons b l => cases b <;> simp

def Code.positive : Code {n : Nat // 0 < n} where
  put n := bits n.val
  inj _ _ h := Subtype.ext (bits_inj h)
  valid := by
    refine (Code.number.valid.and (Test.same (P.arg word)
      (P.const word (word []))).neg).congr ?_
    intro w
    constructor
    · rintro ⟨⟨n,rfl⟩,ne⟩
      exact ⟨⟨n,Nat.pos_of_ne_zero (by rintro rfl; exact ne bits_zero)⟩,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨⟨n.val,rfl⟩,fun h => Nat.ne_of_gt n.property (bits_inj (h.trans bits_zero.symm))⟩

private def digit (a : Nat) := decide (a%2 = 1)

private theorem read (a : Nat) :
    (word (bits a)).fst = D.bit (digit a) ∧ (word (bits a)).snd = word (bits (a/2)) := by
  by_cases h : a = 0
  · subst a; simp [digit,word]
  rw [bits,ite_eq_right h]
  exact ⟨rfl,rfl⟩

private def state (a b : Nat) (c : Bool) :=
  D.pair (word (bits a)) (D.pair (word (bits b)) (D.bit c))

private def stepFlag (a b : Nat) (c : Bool) := if digit a = digit b then c else digit b

private def truth (a b : Nat) (c : Bool) := a < b ∨ (a = b ∧ c = true)

private theorem shift (a b : Nat) (c : Bool) :
    truth (a/2) (b/2) (stepFlag a b c) = truth a b c := by
  apply propext
  by_cases ha : a%2 = 1 <;> by_cases hb : b%2 = 1 <;>
    cases c <;> simp [truth,stepFlag,digit,ha,hb] <;> omega

private theorem step :
    ∃ p : Prog, ∀ a b c, p.eval (state a b c) = state (a/2) (b/2) (stepFlag a b c) := by
  let input (x : Nat × Nat × Bool) := state x.1 x.2.1 x.2.2
  have h := P.arg input
  have a : P input (fun x => D.bit (digit x.1)) := h.fst.fst.cast fun _ => (read _).1
  have b : P input (fun x => D.bit (digit x.2.1)) := h.snd.fst.fst.cast fun _ => (read _).1
  have pc := (a.eq b).cond h.snd.snd b
  obtain ⟨p,hp⟩ := h.fst.snd.pair (h.snd.fst.snd.pair pc)
  refine ⟨p,fun a b c => ?_⟩
  refine (hp (a,b,c)).trans ?_
  change D.pair (word (bits a)).snd (D.pair (word (bits b)).snd
    (if decide (D.bit (digit a) = D.bit (digit b)) then D.bit c else D.bit (digit b))) = _
  rw [(read a).2,(read b).2]
  simp only [state,stepFlag,decide_eq_true_eq]
  split <;> rename_i hh
  · rw [ite_eq_left (Key.bits.inj hh)]
  · rw [ite_eq_right (fun k => hh (congrArg D.bit k))]

private theorem len_shift (n : Nat) :
    (bits (n/2)).length = (bits n).length - 1 := by
  by_cases h : n = 0
  · subst n; simp
  conv => rhs; rw [bits,ite_eq_right h]
  simp

private theorem scan (p : Prog)
    (hp : ∀ a b c, p.eval (state a b c) = state (a/2) (b/2) (stepFlag a b c))
    (cap : TreeTime.D) (n a b : Nat) (c : Bool)
    (small : (bits a).length + (bits b).length ≤ n) (room : 4*n+7 ≤ cap.size) :
    ((List.replicate n D.nil).foldl
      (fun s _ => D.clip cap (p.eval s)) (state a b c)).snd.snd =
      D.bit (flag (truth a b c)) := by
  induction n generalizing a b c with
  | zero =>
    have za : a = 0 := bits_inj
      ((List.length_eq_zero_iff.mp (by omega : (bits a).length = 0)).trans bits_zero.symm)
    have zb : b = 0 := bits_inj
      ((List.length_eq_zero_iff.mp (by omega : (bits b).length = 0)).trans bits_zero.symm)
    subst a b
    cases c <;> simp [truth,flag,state]
  | succ n ih =>
    have bound : (bits (a/2)).length + (bits (b/2)).length ≤ n := by
      rw [len_shift,len_shift]
      omega
    have le : (state (a/2) (b/2) (stepFlag a b c)).size ≤ cap.size := by
      have ha := (Binary.word_bounds (bits (a/2))).2
      have hb := (Binary.word_bounds (bits (b/2))).2
      cases stepFlag a b c <;> simp only [state,D.bit,D.size] <;> omega
    rw [List.replicate_succ,List.foldl_cons,hp,D.clip_eq le,ih _ _ _ bound (by omega),shift]

variable {X : Type} {e : X → TreeTime.D} {a b : X → Nat}

theorem lt_time (ha : P e (fun x => word (bits (a x))))
    (hb : P e (fun x => word (bits (b x)))) : Test e (fun x => a x < b x) := by
  have n := plus (CircuitTime.wordLength.pull _ ha) (CircuitTime.wordLength.pull _ hb)
  obtain ⟨cap,hcap⟩ := plus (times (P.const e (D.num 2)) n) (P.const e (D.num 4))
  obtain ⟨len,hlen⟩ := n
  obtain ⟨init,hinit⟩ := ha.pair (hb.pair (P.const e (D.bit false)))
  obtain ⟨p,hp⟩ := step
  refine ⟨.snd (.snd (.fold len init cap (.comp p (.snd (.snd .arg))))),fun x => ?_⟩
  simp only [Prog.eval,hlen,hinit,D.num,D.items_list,D.snd]
  have bound : 4*((bits (a x)).length + (bits (b x)).length) + 7 ≤ (cap.eval (e x)).size := by
    rw [hcap,D.num_size]
    omega
  have out := scan p hp _ _ (a x) (b x) false (Nat.le_refl _) bound
  simp only [truth,Bool.false_eq_true,and_false,or_false] at out
  exact out

noncomputable def Tickets.below (ha : P e (fun x => word (bits (a x)))) : Tickets e a where
  ok x z := ∃ i, bits i = z ∧ i < a x
  test := by
    let pair (x : X × Nat) := (x.1,bits x.2)
    have dom : Test (src e) (fun x => ∃ y, pair y = x) := by
      refine (Code.number.valid.pull Prod.snd (P.arg (src e)).snd).congr ?_
      exact fun x => ⟨fun ⟨i,h⟩ => ⟨(x.1,i),Prod.ext rfl h⟩,
        fun ⟨y,h⟩ => ⟨y.2,congrArg Prod.snd h⟩⟩
    have h := P.arg (fun y => src e (pair y))
    refine (Test.image pair (fun y => y.2 < a y.1) dom
      (lt_time h.snd (ha.pull Prod.fst h.fst))).congr ?_
    rintro ⟨x,z⟩
    constructor
    · rintro ⟨⟨y,i⟩,eq,hi⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨i,rfl,hi⟩
    · rintro ⟨i,eq,hi⟩
      exact ⟨(x,i),Prod.ext rfl eq,hi⟩
  count x := by
    apply (size_fin (a x)).congr
    refine Iso.ofBijective (fun i => ⟨bits i.val,i.val,rfl,i.isLt⟩) ⟨?_,?_⟩
    · exact fun _ _ h => Fin.ext (bits_inj (congrArg Subtype.val h))
    · rintro ⟨z,i,rfl,hi⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  bound := by
    obtain ⟨p,hp⟩ := bits_length_bound ha
    refine ⟨p,?_⟩
    rintro x z ⟨i,rfl,hi⟩
    exact Nat.le_trans (bits_bound i _ (Nat.lt_trans hi (bits_lt _))) (hp x)

#print axioms Code.number
#print axioms lt_time
#print axioms Tickets.below
end Count.Profile.Member
