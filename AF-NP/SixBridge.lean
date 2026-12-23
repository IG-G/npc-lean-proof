import SixAssembly
import SixExhaustive
import SixSeparation

/-! Discharge the finite premise by combining coverage, phase checks,
and strict separation on all eleven generators. -/
namespace Six

theorem exhaustiveFits (hc : Directory.check traceOK Directory.data = true)
    (hs : Directory.check Separation.valid Directory.data = true)
    (hv : Check.verified = true) : ExhaustiveFits := by
  intro A T C m s u a b c d e f p₀ p₁ p₂ p₃ p₄ tar ht ha cov inj div
  obtain ⟨p,hp,q,rfl,rfl⟩ := exhaustive hv tar ht ha cov inj div
  have fits := (rows_arcs tar ht (rows_checked hc hp q) ha.pos).mp ha
  exact ⟨p,surviving hs hp fits,q,rfl,rfl⟩

#print axioms exhaustiveFits
end Six
