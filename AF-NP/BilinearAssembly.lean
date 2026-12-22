import BilinearTransfer
import BilinearWords
import BilinearTrips
import BilinearIntervals

/-!
The realization theorem for the four disjoint families of labelled solutions.
-/
namespace Bilinear

variable {A : Type} {e : Vec}
    {C X : Lift.Perm A} {m : I → A}

theorem pat_realized (tar : Target C.f m) (ar : Arcs X.f m nextM e)
    (cov : Covered X.f m) {p : Pat} {q : Vec} (hp : p ∈ table) (hfit : Fits p q e) :
    ∃ T : Lift.Perm A, Arcs T.f m p.ret (p.seg q) ∧ Covered T.f m ∧
      phys C.f T.f = X.f := by
  apply realize tar ar cov (ret_inj hp) (seg_pos hp q)
  intro B T' C' m' tar' ht ct
  have ha := (rows_arcs tar' ht (rows_of_mem hp q) ar.pos).mpr hfit
  exact ⟨ha, covered_of_sums ht ha T'.inj (phys_inj _ _) tar'.inj ct (seg_sum hp hfit)⟩

/-- The finite exhaustion statement, separated from the arithmetic
and the construction of each solution. -/
def Exhaustive : Prop :=
  ∀ {A : Type} {T C : Lift.Perm A} {m : I → A} {s : I → I} {d e : Vec},
    Target C.f m → Arcs T.f m s d → Arcs (phys C.f T.f) m nextM e →
    Covered (phys C.f T.f) m → Function.Injective s → (List.ofFn d).sum % 3 = 0 →
    ∃ p ∈ table, ∃ q, s = p.ret ∧ d = p.seg q

variable {a b c d k : Nat}

/-- All tickets give different labelled solutions before any exclusion. -/
theorem tickets_inject (tar : Target C.f m)
    (ar : Arcs X.f m nextM (gaps a b c d k)) (cov : Covered X.f m) :
    ∃ w : Ticket a b c d → Lift.Solutions C.f X.f, Function.Injective w ∧
      ∀ x, Arcs ((w x).val.inv.comp C).f m (pat x).ret ((pat x).seg (coord k x)) ∧
          Covered ((w x).val.inv.comp C).f m := by
  let ψ := auxIso tar X
  have one (x : Ticket a b c d) : ∃ R : Lift.Solutions C.f X.f,
      Arcs (R.val.inv.comp C).f m (pat x).ret ((pat x).seg (coord k x)) ∧
      Covered (R.val.inv.comp C).f m := by
    obtain ⟨T, ht, ct, xt⟩ := pat_realized tar ar cov (pat_mem x) (fits_coord k x)
    let u : {T : Lift.Perm A // phys C.f T.f = X.f} := ⟨T,xt⟩
    refine ⟨ψ.toFun u,?_⟩
    change Arcs (ψ.invFun (ψ.toFun u)).val.f m _ _ ∧ Covered (ψ.invFun (ψ.toFun u)).val.f m
    rw [ψ.left]
    exact ⟨ht,ct⟩
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice one
  refine ⟨w,?_,hw⟩
  intro i j eq
  have hi := (hw i).1
  rw [eq] at hi
  obtain ⟨hs,hd⟩ := hi.unique tar.inj (hw j).1
  exact coord_inj hs hd

/-- An arbitrary solution determines a ticket with these first returns
once the pattern table is known to be exhaustive. -/
theorem ticket_of_solution (ex : Exhaustive) (tar : Target C.f m)
    (ar : Arcs X.f m nextM (gaps a b c d k)) (cov : Covered X.f m)
    (R : Lift.Solutions C.f X.f) :
    ∃ x : Ticket a b c d,
      Arcs (R.val.inv.comp C).f m (pat x).ret ((pat x).seg (coord k x)) := by
  let T := R.val.inv.comp C
  have xt : phys C.f T.f = X.f := ((auxIso tar X).invFun R).property
  have ct := covered_aux tar cov xt
  obtain ⟨l,_⟩ := ar.size X.inj tar.inj cov
  obtain ⟨s,u,ht,hs⟩ := firstArcs T.inj tar.inj (hits_of_covered l T.inj ct)
  have size := sums_eq ht ar T.inj X.inj tar.inj ct cov
  have div : (List.ofFn u).sum % 3 = 0 := by
    rw [size,gaps_sum]
    omega
  have ha : Arcs (phys C.f T.f) m nextM (gaps a b c d k) := by rwa [xt]
  have hc : Covered (phys C.f T.f) m := by rwa [xt]
  obtain ⟨p,hp,q,rfl,rfl⟩ := ex tar ht ha hc hs div
  have fits := (rows_arcs tar ht (rows_of_mem hp q) ar.pos).mp ha
  obtain ⟨x,rfl,rfl⟩ := all_coords hp fits
  exact ⟨x,ht⟩

theorem assembly (ex : Exhaustive) (tar : Target C.f m)
    (ar : Arcs X.f m nextM (gaps a b c d k)) (cov : Covered X.f m) :
    ∃ w : Count.Iso (Ticket a b c d) (Lift.Solutions C.f X.f),
      ∀ x, Arcs ((w.toFun x).val.inv.comp C).f m (pat x).ret ((pat x).seg (coord k x)) ∧
        Covered ((w.toFun x).val.inv.comp C).f m := by
  obtain ⟨w,inj,hw⟩ := tickets_inject tar ar cov
  let ψ := auxIso tar X
  have surj : Function.Surjective w := by
    intro R
    obtain ⟨x,hr⟩ := ticket_of_solution ex tar ar cov R
    refine ⟨x,ψ.symm.inj (Subtype.ext ?_)⟩
    exact uniq tar cov (hw x).1 (hw x).2 (ψ.invFun (w x)).property hr
      (covered_aux tar cov (ψ.invFun R).property) (ψ.invFun R).property
  exact ⟨Count.Iso.ofBijective w ⟨inj,surj⟩,hw⟩

#print axioms pat_realized
#print axioms tickets_inject
#print axioms ticket_of_solution
#print axioms assembly

end Bilinear
