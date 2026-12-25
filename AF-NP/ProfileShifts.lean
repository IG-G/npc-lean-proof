import ProfileEvaluation
import ProfileRealization

/-! The public shift is positive with room to spare, even when the
network has no assignments. Allow extra subdivisions in this estimate. -/
namespace Count.Profile.Schedule
open TreeTime

private theorem upper {A : Type} (f : A → A) (xs : List A) :
    Completion.cycles f xs ≤ xs.length := by
  classical
  induction xs with
  | nil => simp [Completion.cycles]
  | cons i xs ih =>
    rw [Completion.cycles,List.length_cons]
    split <;> omega

variable {a : Net} {L : List a.V} (M : Marks a L)
  (ρ : GraphSlots.Rotation (netGraph M)) (ha : Core.Alternates ρ.next)
  {extra : Nat} (w : Closed M ρ ha extra)

theorem space :
    504*M.T + w.K (portsOf M) ≤ (partition M ρ ha w).l.xs.length := by
  have us := upper (cube w.plan.σ.f) (portsOf M).xs
  have ut := upper (cube w.plan.τ.f) (portsOf M).xs
  have m : (sitesOf M).xs.length = 504*M.T := by
    rw [sitesOf,Core.sites,listed,GraphSlots.cross_length]
    change 168 * ((Lift.Cover.fin M.T).xs.length * 3) = _
    rw [show (Lift.Cover.fin M.T).xs.length = M.T from List.length_ofFn]
    omega
  change _ ≤ (Routing.siteCover (sitesOf M) (portsOf M) w.len).xs.length
  simp only [Routing.Wiring.K,Routing.overhead,Routing.siteCover,Routing.domainCover,
    Routing.wideCover,GraphSAT.combine_length,GraphSlots.cross_length,m]
  rw [show GraphSlots.bits.xs.length = 2 from rfl]
  omega

theorem positive :
    0 < (partition M ρ ha w).B (w.K (portsOf M)) M.T L.length := by
  have := space M ρ ha w
  apply Evaluation.shift_pos <;> omega

#print axioms positive
end Count.Profile.Schedule
