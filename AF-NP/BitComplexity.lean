import BitRun
import BitWord
import BinaryCompleteness

/-!
The bit-string statement. Both the verifier and the reducing program
run on lists of bits. The source machine has an ordinary semi-infinite
tape. Its state set, alphabet and transition rule are fixed at all lengths.
-/
namespace TreeTime
open Reduction BitRun

/-- Count conversion of the input word and reading the output stream. -/
def translate (p : Prog) (w : Bits) : Bits × Nat :=
  let encoded := packWord w
  let y := BitRun.run p encoded
  (unpackWord y.1, w.length + encoded.length + y.2 + y.1.length + 2)

/-- The certificate can be any bit string. On a malformed code, reject
before entering the interpreter. Compare the output with the three-bit
code for true. -/
def check (p : Prog) (w z : Bits) : Bool × Nat :=
  let read := Prefix.split z
  match read.1 with
  | (_ :: _, []) =>
    let x := packWord w
    let y := BitRun.run p (BitRun.pair x z)
    let test := Prefix.compare [true,false,false] y.1
    (test.1.1,read.2 + w.length + 2*x.length + z.length + y.2 + test.2 + 5)
  | _ => (false,read.2 + 2)

private theorem checked (p : Prog) (w : Bits) (z : D) :
    (check p w z.bits).1 = true ↔ p.eval (.pair (word w) z) = D.bit true := by
  have v := Prefix.valid_iff z.bits |>.mpr ⟨z,rfl⟩
  unfold Prefix.valid at v
  unfold check
  dsimp only
  split
  · rw [packWord_eq]
    change (Prefix.compare (D.bit true).bits (BitRun.run p (D.pair (word w) z).bits).1).1.1 =
      true ↔ _
    rw [BitRun.value,Prefix.compare_ok]
    exact ⟨fun h => (D.bits_inj (of_decide_eq_true h)).symm,
      fun h => decide_eq_true (congrArg D.bits h.symm)⟩
  · split at v <;> first | contradiction | grind

private theorem parsed (p : Prog) (w z : Bits) (yes : (check p w z).1 = true) :
    ∃ a : D, z = a.bits := by
  apply (Prefix.valid_iff z).mp
  unfold Prefix.valid
  unfold check at yes
  dsimp only at yes
  split at yes <;> first | contradiction | grind

private theorem check_bound (p : Prog) (w z : Bits) (k : Nat)
    (time : ∀ a : D, z = a.bits → p.cost (.pair (word w) a) ≤ k) :
    (check p w z).2 ≤ 32*k + 12*w.length + 10*z.length + 60 := by
  have r := Prefix.split_cost_raw z
  unfold check
  dsimp only
  split
  · have v : Prefix.valid z = true := by unfold Prefix.valid; grind
    obtain ⟨a,rfl⟩ := (Prefix.valid_iff z).mp v
    rw [packWord_eq]
    have work := Nat.le_trans (BitRun.work p (.pair (word w) a))
      (Nat.mul_le_mul_left 32 (time a rfl))
    have pack := (word_length w).2
    have tiny : (Prefix.compare [true,false,false]
        (BitRun.run p (D.pair (word w) a).bits).1).2 ≤ 17 := by
      exact Prefix.true_cost _
    rw [D.bits_length,show BitRun.pair (word w).bits a.bits = (D.pair (word w) a).bits from rfl]
    omega
  · omega

/-- This bound uses combined length and has no certificate size hypothesis. -/
theorem check_polynomial (p : Prog) :
    ∃ b : Poly, ∀ w z : Bits, (check p w z).2 ≤ b.val (w.length + z.length) := by
  let size := Poly.lit 4 * Poly.X + Poly.lit 2
  refine ⟨Poly.lit 32 * size.subst p.bound + Poly.lit 12 * Poly.X + Poly.lit 60, ?_⟩
  intro w z
  refine Nat.le_trans (check_bound p w z (p.bound.val (size.val (w.length + z.length))) ?_) ?_
  · rintro a rfl
    have le : (D.pair (word w) a).size ≤ size.val (w.length + a.bits.length) := by
      have := (word_length w).2
      simp only [size,Poly.val,D.bits_length,D.size]
      omega
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (p.cost_bound _) (p.bound.mono le))
  · simp only [Poly.val,Poly.val_subst]
    omega

/-- The bound on a certificate and the verification time depend only
on the original input length. Soundness even covers oversized strings. -/
def HasVerifier (L : Bits → Prop) :=
  ∃ (p : Prog) (b t : Poly),
    (∀ w z, (check p w z).1 = true → L w) ∧
    (∀ w, L w ↔ ∃ z : Bits, z.length ≤ b.val w.length ∧ (check p w z).1 = true) ∧
    ∀ w z : Bits, z.length ≤ b.val w.length → (check p w z).2 ≤ t.val w.length

theorem verifier_bits : HasVerifier Problem := by
  obtain ⟨p,b,t,valid,ok,time⟩ := binary_verifier
  have good (w z : Bits) (h : (check p w z).1 = true) : Problem w := by
    obtain ⟨a,rfl⟩ := parsed _ _ _ h
    exact valid w a ((checked p w a).mp h)
  refine ⟨p,b,Poly.lit 32*t + Poly.lit 12*Poly.X + Poly.lit 10*b + Poly.lit 60,
    good,?_,?_⟩
  · intro w
    constructor
    · intro yes
      obtain ⟨a,size,h⟩ := (ok w).mp yes
      exact ⟨a.bits,by simpa using size,(checked p w a).mpr h⟩
    · rintro ⟨z,_,h⟩
      exact good w z h
  · intro w z small
    refine Nat.le_trans (check_bound p w z (t.val w.length) ?_) ?_
    · rintro a rfl
      exact time w a (by simpa only [D.bits_length] using small)
    · simp only [Poly.val]; omega

/-- The output is always a valid permutation table of positive degree.
The polynomial accounts for both computation and the emitted bits. -/
def MachineHard (L : Bits → Prop) :=
  ∀ {S A : Type} (m : TapeMachine S A) (q : Poly),
    ∃ (p : Prog) (b : Poly) (f : Bits → Target), ∀ w,
      let r := translate p w
      r.1 = Binary.encode (tableEntries (f w)) ∧
      Binary.parse r.1 = some (tableEntries (f w)) ∧
      (m.Accepts w (q.val w.length) ↔ L r.1) ∧
      (m.Accepts w (q.val w.length) ↔ ∃ R : Lift.Perm (Fin (f w).degree), ∀ i,
        (f w).table.f i = R.f (R.f (Lift.physical (R.f i)))) ∧
      r.2 + r.1.length ≤ b.val w.length

theorem hardness_bits : MachineHard Problem := by
  intro S A m q
  obtain ⟨f,p,b,h⟩ := machine_reduction m q
  refine ⟨p,Poly.lit 40*b + Poly.lit 5*Poly.X + Poly.lit 4,f,?_⟩
  intro w
  obtain ⟨eq,read,sat,sol,cost⟩ := h w
  let y := Binary.encode (tableEntries (f w))
  have pack := (word_length w).2
  have output := (word_length y).2
  have work := BitRun.work p (word w)
  dsimp only [translate]
  rw [packWord_eq,BitRun.value,eq,unpackWord_eq]
  refine ⟨rfl,read,sat,sol,?_⟩
  simp only [D.bits_length, Poly.val]
  change p.cost (word w) + y.length ≤ b.val w.length at cost
  change w.length + (word w).size + _ + (word y).size + 2 + y.length ≤ _
  omega

/-- Uniform network completeness, polynomial bit verification and
many-one hardness for all polynomially clocked tape machines. -/
theorem explicit_table_np_complete :
    NPComplete word Problem ∧ HasVerifier Problem ∧ MachineHard Problem :=
  ⟨binary_complete,verifier_bits,hardness_bits⟩

#print axioms check_polynomial
#print axioms verifier_bits
#print axioms hardness_bits
#print axioms explicit_table_np_complete
end TreeTime
