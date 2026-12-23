import SixCertificate

/-! Composition rules for kernel evaluation of the two directory checks.
The root test includes the current entry, even when both children are empty. -/
namespace Six.Directory

def child (right : Bool) : Directory → Directory
  | .nil => .nil
  | .node _ _ _ l r => if right then r else l

def here (test : Pat → List Int → Bool) : Directory → Bool
  | .nil => true
  | .node k ws y _ _ => test (entry k ws) y

def localOK (d : Directory) := here traceOK d && here Separation.valid d

def both (d : Directory) := check traceOK d && check Separation.valid d

theorem merge (d : Directory) (root : localOK d = true)
    (left : both (child false d) = true) (right : both (child true d) = true) :
    both d = true := by
  cases d with
  | nil => rfl
  | node k ws y l r =>
    simp only [localOK, here, child, Bool.false_eq_true, ite_false, ite_true,
      both, Bool.and_eq_true] at root left right
    rw [both,check,check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨⟨root.1,left.1⟩,right.1⟩,⟨⟨root.2,left.2⟩,right.2⟩⟩

theorem certify (ht : both data = true) (hv : Check.verified = true) :
    certificate = true := by
  unfold certificate
  exact Bool.and_eq_true_iff.mpr ⟨ht,hv⟩

#print axioms certify
end Six.Directory
