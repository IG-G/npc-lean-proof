import BilinearCheck

/-! The kernel evaluates the fixed finite traversal. -/
namespace Bilinear.Check

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem verified_eq : verified = true := by decide +kernel

#print axioms verified_eq

end Bilinear.Check
