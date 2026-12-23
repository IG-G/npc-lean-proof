import SixExhaustion
import SixContraction
import SixKey
import SixStamps

/-! No assumption of block preservation enters the finite check. A
physical first-return system supplies compatible stamps for the
contraction, hence a member of the checked table. -/
namespace Six

theorem exhaustive (hv : Check.verified = true) : Exhaustive := by
  intro A T C m s d e tar ar ax cov hs sum
  obtain ⟨L,h,t⟩ := Check.stamps tar ar ax cov
  obtain ⟨z,eq,ok⟩ := Check.packed hs h t hv
  exact Check.unpack ar.pos sum eq ok

#print axioms exhaustive

end Six
