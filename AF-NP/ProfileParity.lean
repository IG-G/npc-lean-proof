import ProfileShifts
import ProfileRoutingParity

/-! Choice of the parity of the shift. Both choices work on the whole
fibre with the very same multiplier, even if it is empty. -/
namespace Count.Profile
open Schedule TreeTime

def degreeCap (T : Nat) := 612 * (6024*T+6) * (6024*T+6)

namespace Schedule
variable {a : Net} {L : List a.V} (M : Marks a L)
  (ρ : GraphSlots.Rotation (netGraph M)) (ha : Core.Alternates ρ.next)
  {extra : Nat} (w : Closed M ρ ha extra)

noncomputable def shift := (partition M ρ ha w).B (w.K (portsOf M)) M.T L.length

theorem shift_bound :
    2 * (shift M ρ ha w + L.length) < (partition M ρ ha w).n := by
  have h := positive M ρ ha w
  have := M.pos
  have b := M.count
  unfold shift Partition.B offset
  unfold Partition.B offset at h
  omega

theorem flip (p : Core.Port (Ed M.T)) :
    shift M ρ ha w % 2 + shift M ρ ha (w.pad p) % 2 = 1 := by
  have eq := w.pad_K (portsOf M) p
  have pos := positive M ρ ha (w.pad p)
  unfold shift
  rw [eq] at pos ⊢
  exact Evaluation.shift_flip _ _ _ _ _ (w.pad_J (sitesOf M) (portsOf M) (anchor M) p)
    (positive M ρ ha w) pos

theorem parity_choice (w : Closed M ρ ha) (b : Nat) :
    ∃ (e : Nat) (v : Closed M ρ ha e),
      (partition M ρ ha v).n ≤ degreeCap M.T ∧ shift M ρ ha v % 2 = b % 2 := by
  let p : Core.Port (Ed M.T) := .prod ((⟨0,M.pos⟩,.mid),true) true .A
  have h := site_limit M ρ ha w
  have bound {I : Type} (z : Partition I) (le : z.l.xs.length ≤ 6024*M.T+6) :
      z.n ≤ degreeCap M.T :=
    Nat.le_trans z.degree_bound (Nat.mul_le_mul (Nat.mul_le_mul_left 612 le) le)
  by_cases eq : shift M ρ ha w % 2 = b % 2
  · exact ⟨0,w,bound _ (by omega),eq⟩
  have changed := flip M ρ ha w p
  refine ⟨6,w.pad p,bound _ ?_,by omega⟩
  unfold partition
  rw [w.pad_size]
  exact Nat.add_le_add_right h _

end Schedule

theorem prescribed_parity (a : Net) (L : List a.V) (b : Nat) :
    ∃ (t : Reduction.Target) (B : Nat),
      t.degree ≤ degreeCap (markCount a L) ∧ 0 < B ∧ B % 2 = b % 2 ∧
      2 * (B + L.length) < t.degree ∧ Shifted t (multiplier a L) B (counts a L) := by
  obtain ⟨M,size⟩ := marks_exists a L
  obtain ⟨ρ,ha⟩ := Core.alternating_exists (netGraph M) (listed M.T)
  obtain ⟨w⟩ := Routing.normal_exists (Core.good ρ) (sitesOf M) (portsOf M)
    (wiring M.e) (Core.normalize ρ ha) Core.len
  obtain ⟨_,v,bound,par⟩ := parity_choice M ρ ha w b
  obtain ⟨t,e,eq,ok⟩ := scheduled M ρ ha v
  exact ⟨t,shift M ρ ha v,by rw [eq,← size]; exact bound,Schedule.positive M ρ ha v,par,
    by rw [eq]; exact shift_bound M ρ ha v,from_map M size t _ e ok⟩

#print axioms Schedule.shift_bound
#print axioms Schedule.flip
#print axioms Schedule.parity_choice
#print axioms prescribed_parity
end Count.Profile
