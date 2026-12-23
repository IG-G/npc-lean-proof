import SixCheck
import SixWords
import SixSeparation

/-! All finite obligations are closed Boolean expressions. No external
list of preimages, completeness claim or bound on the inputs is needed. -/
namespace Six

def certificate : Bool :=
  Directory.check traceOK Directory.data &&
  Directory.check Separation.valid Directory.data &&
  Check.verified

theorem certificate_iff : certificate = true ↔
    Directory.check traceOK Directory.data = true ∧
    Directory.check Separation.valid Directory.data = true ∧
    Check.verified = true := by
  unfold certificate
  rw [Bool.and_eq_true,Bool.and_eq_true,and_assoc]

#print axioms certificate_iff
end Six
