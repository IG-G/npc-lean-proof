/-!
Section 172, the forcing observation in the general form.

`GraphColouring` proves this gadget by gadget, for the parts that the
construction creates, and assembles the instances in `Solves.forced`.
The statements here are the same observation for an arbitrary labelling
of the points by parts, with no reference to the construction: if `x`
preserves every part and satisfies `x^2 H x = J`, then `x` carries
`U` intersect the `J`-preimage of `V` onto `U` intersect the
`H`-preimage of `V`, and `x^2` carries `V` intersect `H U` onto
`V` intersect `J U`.

Membership of a part is `part i = u`, so an intersection is a pair of
such equations and the two statements are pointwise. `parts` and `onto`
are the two directions of the first; `cube` is the second. Default
imports only.
-/
namespace Forcing

variable {I : Type} {β : Type}

/-- `x` maps `U` intersect the `J`-preimage of `V` into `U` intersect
the `H`-preimage of `V`. -/
theorem parts (x H J : I → I) (part : I → β)
    (same : ∀ i, part (x i) = part i)
    (eq : ∀ i, J i = x (x (H (x i)))) (w : I) :
    part (x w) = part w ∧ part (H (x w)) = part (J w) := by
  refine ⟨same w, ?_⟩
  rw [eq w, same (x (H (x w))), same (H (x w))]

/-- The map of the previous statement is onto: every point of `U`
intersect the `H`-preimage of `V` is `x` of a point of `U` intersect the
`J`-preimage of `V`. Surjectivity of `x` is the only extra hypothesis,
and the two sets then have the same elements up to `x`. -/
theorem onto (x H J : I → I) (part : I → β)
    (same : ∀ i, part (x i) = part i)
    (eq : ∀ i, J i = x (x (H (x i))))
    (surj : ∀ y, ∃ w, x w = y) (y : I) :
    ∃ w, x w = y ∧ part w = part y ∧ part (J w) = part (H y) := by
  obtain ⟨w, rfl⟩ := surj y
  obtain ⟨hw, hJ⟩ := parts x H J part same eq w
  exact ⟨w, rfl, hw.symm, hJ.symm⟩

/-- `x^2 H = J x⁻¹`, so `x^2` carries `V` intersect `H U` onto `V`
intersect `J U`: the image of `H i` is `J` of a point in the part of
`i`, and `x^2` preserves parts. -/
theorem cube (x xi H J : I → I) (part : I → β)
    (right : ∀ i, x (xi i) = i)
    (same : ∀ i, part (x i) = part i)
    (eq : ∀ i, J i = x (x (H (x i)))) (i : I) :
    x (x (H i)) = J (xi i) ∧ part (xi i) = part i
      ∧ part (x (x (H i))) = part (H i) := by
  have e : J (xi i) = x (x (H i)) := by rw [eq (xi i), right i]
  have p : part (xi i) = part i := by rw [← same (xi i), right i]
  exact ⟨e.symm, p, by rw [same (x (H i)), same (H i)]⟩

#print axioms parts
#print axioms onto
#print axioms cube

end Forcing
