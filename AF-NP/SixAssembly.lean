import SixTransfer
import SixWords
import SixTrips
import SixIntervals

/-!
The realization theorem for the six disjoint families of labelled solutions.
-/
namespace Six

variable {A : Type} {g : Vec}
    {C X : Lift.Perm A} {m : I → A}

theorem pat_realized (tar : Target C.f m) (ar : Arcs X.f m nextM g)
    (cov : Covered X.f m) {p : Pat} {q : Vec} (hp : p ∈ table) (hfit : Fits p q g) :
    ∃ T : Lift.Perm A, Arcs T.f m p.ret (p.seg q) ∧ Covered T.f m ∧
      phys C.f T.f = X.f := by
  apply realize tar ar cov (ret_inj hp) (seg_pos hp q)
  intro B T' C' m' tar' ht ct
  have ha := (rows_arcs tar' ht (rows_survivor hp q) ar.pos).mpr hfit
  exact ⟨ha, covered_of_sums ht ha T'.inj (phys_inj _ _) tar'.inj ct (seg_sum hp hfit)⟩

/-- The arithmetic and geometric interface to the finite check.
Only the prescribed gaps are in scope. Every physically admissible
pattern must be one of the six selected entries. -/
def ExhaustiveFits : Prop :=
  ∀ {A : Type} {T C : Lift.Perm A} {m : I → A} {s : I → I} {u : Vec}
    {a b c d e f p₀ p₁ p₂ p₃ p₄ : Nat},
    Target C.f m → Arcs T.f m s u →
    Arcs (phys C.f T.f) m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄) →
    Covered (phys C.f T.f) m → Function.Injective s → (List.ofFn u).sum % 3 = 0 →
    ∃ p ∈ table, ∃ q, s = p.ret ∧ u = p.seg q

variable {a b c d e f p₀ p₁ p₂ p₃ p₄ : Nat}

/-- All tickets give different labelled solutions before any exclusion. -/
theorem tickets_inject (tar : Target C.f m)
    (ar : Arcs X.f m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄)) (cov : Covered X.f m) :
    ∃ φ : Ticket a b c d e f → Lift.Solutions C.f X.f, Function.Injective φ ∧
      ∀ x, Arcs ((φ x).val.inv.comp C).f m (pat x).ret ((pat x).seg (coord p₀ p₁ p₂ p₃ p₄ x)) ∧
          Covered ((φ x).val.inv.comp C).f m := by
  let ψ := auxIso tar X
  have one (x : Ticket a b c d e f) : ∃ R : Lift.Solutions C.f X.f,
      Arcs (R.val.inv.comp C).f m (pat x).ret ((pat x).seg (coord p₀ p₁ p₂ p₃ p₄ x)) ∧
      Covered (R.val.inv.comp C).f m := by
    obtain ⟨T, ht, ct, xt⟩ := pat_realized tar ar cov (pat_mem x) (fits_coord p₀ p₁ p₂ p₃ p₄ x)
    let u : {T : Lift.Perm A // phys C.f T.f = X.f} := ⟨T,xt⟩
    refine ⟨ψ.toFun u,?_⟩
    change Arcs (ψ.invFun (ψ.toFun u)).val.f m _ _ ∧ Covered (ψ.invFun (ψ.toFun u)).val.f m
    rw [ψ.left]
    exact ⟨ht,ct⟩
  obtain ⟨φ, hw⟩ := Classical.axiomOfChoice one
  refine ⟨φ,?_,hw⟩
  intro i j eq
  have hi := (hw i).1
  rw [eq] at hi
  obtain ⟨hs,hd⟩ := hi.unique tar.inj (hw j).1
  exact coord_inj hs hd

/-- An arbitrary solution determines a ticket with these first returns
once the pattern table is known to be exhaustive. -/
theorem ticket_of_solution (ex : ExhaustiveFits) (tar : Target C.f m)
    (ar : Arcs X.f m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄)) (cov : Covered X.f m)
    (R : Lift.Solutions C.f X.f) :
    ∃ x : Ticket a b c d e f,
      Arcs (R.val.inv.comp C).f m (pat x).ret ((pat x).seg (coord p₀ p₁ p₂ p₃ p₄ x)) := by
  let T := R.val.inv.comp C
  have xt : phys C.f T.f = X.f := ((auxIso tar X).invFun R).property
  have ct := covered_aux tar cov xt
  obtain ⟨cover,_⟩ := ar.size X.inj tar.inj cov
  obtain ⟨s,u,ht,hs⟩ := firstArcs T.inj tar.inj (hits_of_covered cover T.inj ct)
  have size := sums_eq ht ar T.inj X.inj tar.inj ct cov
  have div : (List.ofFn u).sum % 3 = 0 := by
    rw [size,gaps_sum]
    omega
  have ha : Arcs (phys C.f T.f) m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄) := by rwa [xt]
  have hc : Covered (phys C.f T.f) m := by rwa [xt]
  obtain ⟨p,hp,q,rfl,rfl⟩ := ex tar ht ha hc hs div
  have fits := (rows_arcs tar ht (rows_survivor hp q) ar.pos).mp ha
  obtain ⟨x,rfl,rfl⟩ := all_coords hp fits
  exact ⟨x,ht⟩

theorem assembly (ex : ExhaustiveFits) (tar : Target C.f m)
    (ar : Arcs X.f m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄)) (cov : Covered X.f m) :
    ∃ φ : Count.Iso (Ticket a b c d e f) (Lift.Solutions C.f X.f),
      ∀ x, Arcs ((φ.toFun x).val.inv.comp C).f m (pat x).ret ((pat x).seg (coord p₀ p₁ p₂ p₃ p₄ x)) ∧
        Covered ((φ.toFun x).val.inv.comp C).f m := by
  obtain ⟨φ,inj,hw⟩ := tickets_inject tar ar cov
  let ψ := auxIso tar X
  have surj : Function.Surjective φ := by
    intro R
    obtain ⟨x,hr⟩ := ticket_of_solution ex tar ar cov R
    refine ⟨x,ψ.symm.inj (Subtype.ext ?_)⟩
    exact uniq tar cov (hw x).1 (hw x).2 (ψ.invFun (φ x)).property hr
      (covered_aux tar cov (ψ.invFun R).property) (ψ.invFun R).property
  exact ⟨Count.Iso.ofBijective φ ⟨inj,surj⟩,hw⟩

#print axioms pat_realized
#print axioms tickets_inject
#print axioms ticket_of_solution
#print axioms assembly

end Six
