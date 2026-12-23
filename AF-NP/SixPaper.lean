import SixAddition
import SixSupport
import BilinearPaper

/-! A statement in ordinary functions and cycle representatives,
with the distances from the eleven rows in Section 1. -/
namespace Six
namespace Paper
open Count TreeTime.DefinitionAudit
open Bilinear.Paper (Solutions representatives size cycles_eq)

def expected (a b c d e f : Nat) : Nat → Nat → Nat
  | 0, 0 => a
  | 1, 0 => b
  | 0, 1 => c
  | 1, 1 => d
  | 2, 0 => e
  | 2, 1 => f
  | _, _ => 0

private theorem positions (a b c d e f i j : Nat) :
    value a b c d e f i j = expected a b c d e f i j := by
  rcases i with _|_|_|i <;> rcases j with _|_|j <;> simp [value,expected]

def distances (a b c d e f k l m n o : Nat) : Fin 12 → Nat
  | 0 => 25*a+25*b+22*c+20*d+17*e+15*f+24*k+26*l+50*m+40*n+57*o
  | 1 => 14*a+16*b+13*c+12*d+12*e+11*f+14*k+17*l+33*m+27*n+36*o
  | 2 => 16*a+19*b+17*c+14*d+13*e+12*f+17*k+20*l+37*m+30*n+41*o
  | 3 => 9*a+11*b+9*c+8*d+7*e+6*f+9*k+11*l+20*m+16*n+22*o
  | 4 => 25*a+25*b+21*c+20*d+19*e+16*f+24*k+27*l+53*m+43*n+59*o
  | 5 => 15*a+16*b+14*c+12*d+12*e+10*f+15*k+17*l+32*m+27*n+36*o
  | 6 => 24*a+24*b+20*c+20*d+18*e+16*f+24*k+26*l+52*m+42*n+58*o
  | 7 => 6*a+4*b+4*c+4*d+2*e+2*f+4*k+4*l+8*m+6*n+10*o
  | 8 => 30*a+32*b+28*c+24*d+22*e+20*f+30*k+34*l+64*m+52*n+72*o
  | 9 => 22*a+24*b+20*c+18*d+18*e+16*f+23*k+26*l+50*m+41*n+55*o
  | 10 => 16*a+18*b+16*c+12*d+14*e+12*f+16*k+20*l+38*m+30*n+40*o
  | _ => 5*a+2*b+2*c+4*d+2*e+2*f+4*k+3*l+7*m+6*n+9*o

private theorem rows (a b c d e f k l m n o : Nat) :
    distances a b c d e f k l m n o = gaps a b c d e f k l m n o := by
  funext i
  revert i
  apply twelve
  all_goals simp only [gaps,va,vb,vc,vd,ve,vf,vk,vl,vm,vn,vo,vec,distances] <;> omega

/-- Pair the first six markers consecutively and reverse the last six. -/
def partner (i : Fin 12) : Fin 12 :=
  if i.val < 6 then (if i.val % 2 = 0 then i+1 else i-1) else Fin.ofNat 12 (17-i.val)

/-- The same six-pair target works for all exponent pairs. The
cardinality counts underlying bijections, with no inverse fields. -/
theorem section1 (ex : ExhaustiveFits) (a b c d e f p₀ p₁ p₂ p₃ p₄ : Nat)
    (pos : 0 < a+b+c+d+e+f+p₀+p₁+p₂+p₃+p₄) :
    ∃ (n : Nat) (h : 0 < n) (C : Fin n → Fin n) (m : Fin 12 → Fin n),
      n = 207*a+216*b+186*c+168*d+156*e+138*f+204*p₀+231*p₁+444*p₂+360*p₃+495*p₄ ∧
      Bij C ∧ (representatives C).length + 6 = n ∧
      Function.Injective m ∧ (m 0).val = 0 ∧
      (∀ i, m (i+1) = iter (predMod h) (distances a b c d e f p₀ p₁ p₂ p₃ p₄ i) (m i)) ∧
      (∀ i, C (m i) = m (partner i)) ∧ (∀ x, (∀ i, x ≠ m i) → C x = x) ∧
      ∀ i j, Size (Solutions h C i j) (expected a b c d e f i j) := by
  obtain ⟨n,C,m,deg,h,root,tar,ar,eq⟩ := construction ex a b c d e f p₀ p₁ p₂ p₃ p₄ pos
  refine ⟨n,h,C.f,m,deg,⟨C.inj,fun x => ⟨_,C.right x⟩⟩,?_,tar.inj,root,?_,?_,tar.fix,?_⟩
  · rw [← cycles_eq]
    exact (target_cycles (Lift.Cover.fin n) tar).trans List.length_ofFn
  · have phys : predMod h = @Lift.physical n := funext fun x => Fin.ext (Lift.physical_val x).symm
    rw [phys,rows]
    exact fun i => (ar.stop i).symm
  · have pairs : ∀ i : Fin 12, mate i = partner i := by decide
    exact fun i => (tar.swap i).trans (congrArg m (pairs i))
  · intro i j
    rw [← positions,← eq]
    exact size h C i j

/-- The attainable coefficient functions at defect six and degree
divisible by three are exactly those supported in this rectangle. -/
theorem rectangle (ex : ExhaustiveFits) (P : Nat → Nat → Nat) :
    (∃ (n : Nat) (C : Lift.Perm (Fin n)), 0 < n ∧ n % 3 = 0 ∧
      (representatives C.f).length + 6 = n ∧
      ∀ i j, Bilinear.coefficient C i j = P i j) ↔
    (∀ i j, 0 < P i j → i ≤ 2 ∧ j ≤ 1) := by
  constructor
  · rintro ⟨n,C,h,res,defect,eq⟩ i j hit
    rw [← cycles_eq] at defect
    exact support_six (C := C) h defect res i j (by rwa [eq])
  · intro support
    obtain ⟨n,C,h,deg,defect,eq⟩ :=
      universal ex (P 0 0) (P 1 0) (P 0 1) (P 1 1) (P 2 0) (P 2 1)
    refine ⟨n,C,h,by split at deg <;> omega,by rwa [← cycles_eq],?_⟩
    intro i j
    rw [eq,positions]
    have zero : 2 < i ∨ 1 < j → P i j = 0 := by
      have := support i j
      omega
    rcases i with _|_|_|i <;> rcases j with _|_|j
    all_goals first | rfl | exact (zero (by omega)).symm

#print axioms rectangle
#print axioms section1
end Paper
end Six
