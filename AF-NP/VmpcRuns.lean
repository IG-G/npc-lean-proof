import Vmpc

/-!
Public roles and the rigidity of long runs, after Section 2 of the bidual
core theorem. Each point is fixed, reverse, or exceptional for the target.
A fixed point is never the physical predecessor of a reverse point, so a
run of fixed points ends immediately before an exceptional point and a run
of reverse points begins immediately after one. On the fixed part the cube
of a solution is forced: it agrees there with the physical predecessor.
These are the local facts; the count of runs is not formalized here.
-/
namespace Lift

variable {n : Nat}

/-- The target leaves the point where it is. -/
def Fixed (Q : Perm (Fin n)) (u : Fin n) : Prop := Q.f u = u

/-- The target sends the point to its physical predecessor. -/
def Reverse (Q : Perm (Fin n)) (u : Fin n) : Prop := Q.f u = physical u

/-- The point counted by the parameter: neither of the two public roles. -/
def Exceptional (Q : Perm (Fin n)) (u : Fin n) : Prop :=
  ¬ Fixed Q u ∧ ¬ Reverse Q u

theorem physical_ne (h : 1 < n) (u : Fin n) : physical u ≠ u := by
  intro e
  have := congrArg Fin.val e
  simp only [physical] at this
  split at this <;> omega

/-- The two public roles exclude each other. -/
theorem fixed_not_reverse (h : 1 < n) {Q : Perm (Fin n)} {u : Fin n}
    (hf : Fixed Q u) : ¬ Reverse Q u := by
  intro hr
  exact physical_ne h u (hr.symm.trans hf)

/-- No physical edge goes from a fixed point to a reverse point: the two
would share a public image. -/
theorem no_fixed_before_reverse (h : 1 < n) {Q : Perm (Fin n)} {u : Fin n}
    (hf : Fixed Q u) : ¬ Reverse Q (succMod u) := by
  intro hr
  rw [Reverse, physical_succMod] at hr
  have same : succMod u = u := Q.inj (hr.trans hf.symm)
  have e := congrArg physical same
  rw [physical_succMod] at e
  exact physical_ne h u e.symm

/-- A run of fixed points ends immediately before an exceptional point. -/
theorem fixed_run_end (h : 1 < n) {Q : Perm (Fin n)} {u : Fin n}
    (hf : Fixed Q u) :
    Fixed Q (succMod u) ∨ Exceptional Q (succMod u) := by
  by_cases hnext : Fixed Q (succMod u)
  · exact Or.inl hnext
  · exact Or.inr ⟨hnext, no_fixed_before_reverse h hf⟩

/-- A run of reverse points begins immediately after an exceptional point. -/
theorem reverse_run_start (h : 1 < n) {Q : Perm (Fin n)} {u : Fin n}
    (hr : Reverse Q u) :
    Reverse Q (physical u) ∨ Exceptional Q (physical u) := by
  by_cases hprev : Reverse Q (physical u)
  · exact Or.inl hprev
  · refine Or.inr ⟨?_, hprev⟩
    intro hf
    exact no_fixed_before_reverse h hf (by rwa [succMod_physical])

/-- Rigidity on the fixed part. If a solution sends `u` to a fixed point of
the target, its cube sends `u` to the physical predecessor of `u`. This is
the pointwise form of `S P^3 = P^(-1) Q P` restricted to that part. -/
theorem cube_on_fixed {Q P : Perm (Fin n)} (sol : ∀ x, Q.f x = vmpc P x)
    {u : Fin n} (hf : Fixed Q (P.f u)) :
    P.f (P.f (P.f u)) = physical u := by
  have e : P.f (succMod (P.f (P.f (P.f u)))) = P.f u := (sol (P.f u)).symm.trans hf
  have step : succMod (P.f (P.f (P.f u))) = u := P.inj e
  have back := congrArg physical step
  rwa [physical_succMod] at back

/-- The same statement in the form used by the equation of this base: for
`C = R^2 X R`, on the part where the inverse target is fixed, the cube of
`R^(-1)` is forced. -/
theorem cube_on_fixed_target {C R : Perm (Fin n)}
    (sol : ∀ a, C.f a = R.f (R.f (physical (R.f a))))
    {u : Fin n} (hf : Fixed C.inv (R.inv.f u)) :
    R.inv.f (R.inv.f (R.inv.f u)) = physical u :=
  cube_on_fixed (fun x => (vmpc_iff C R).mp sol x) hf

#print axioms physical_ne
#print axioms fixed_not_reverse
#print axioms no_fixed_before_reverse
#print axioms fixed_run_end
#print axioms reverse_run_start
#print axioms cube_on_fixed
#print axioms cube_on_fixed_target

end Lift
