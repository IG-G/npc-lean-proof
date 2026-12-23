import SixCertificate

/-! Optional compiler-backed evaluation. This file is deliberately
outside the standard-axiom build. See lean-six.md for the trust boundary. -/
namespace Six.Native

theorem passed : certificate = true := by native_decide

#print axioms passed
end Six.Native
