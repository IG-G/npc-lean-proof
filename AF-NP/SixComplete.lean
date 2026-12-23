import SixBridge
import SixPaper
import SixCertificate

/-! A single closed finite premise for the six-coefficient theorem.
All requests, including zero and all five padding coordinates, are
quantified in the conclusion, independently of the certificate. -/
namespace Six
open Count TreeTime.DefinitionAudit
open Bilinear.Paper (Solutions representatives)

def Realization : Prop :=
  ∀ (a b c d e f p₀ p₁ p₂ p₃ p₄ : Nat), 0 < a+b+c+d+e+f+p₀+p₁+p₂+p₃+p₄ →
    ∃ (n : Nat) (h : 0 < n) (C : Fin n → Fin n) (m : Fin 12 → Fin n),
      n = 207*a+216*b+186*c+168*d+156*e+138*f+204*p₀+231*p₁+444*p₂+360*p₃+495*p₄ ∧
      Bij C ∧ (representatives C).length + 6 = n ∧
      Function.Injective m ∧ (m 0).val = 0 ∧
      (∀ i, m (i+1) = iter (predMod h) (Paper.distances a b c d e f p₀ p₁ p₂ p₃ p₄ i) (m i)) ∧
      (∀ i, C (m i) = m (Paper.partner i)) ∧ (∀ x, (∀ i, x ≠ m i) → C x = x) ∧
      ∀ i j, Size (Solutions h C i j) (Paper.expected a b c d e f i j)

def Rectangle : Prop :=
  ∀ P : Nat → Nat → Nat,
    (∃ (n : Nat) (C : Lift.Perm (Fin n)), 0 < n ∧ n % 3 = 0 ∧
      (representatives C.f).length + 6 = n ∧
      ∀ i j, Bilinear.coefficient C i j = P i j) ↔
    (∀ i j, 0 < P i j → i ≤ 2 ∧ j ≤ 1)

theorem covered (h : certificate = true) : ExhaustiveFits := by
  obtain ⟨words,cuts,walk⟩ := certificate_iff.mp h
  exact exhaustiveFits words cuts walk

theorem realization (h : certificate = true) : Realization :=
  Paper.section1 (covered h)

theorem classification (h : certificate = true) : Rectangle :=
  Paper.rectangle (covered h)

#print axioms covered
#print axioms realization
#print axioms classification
end Six
