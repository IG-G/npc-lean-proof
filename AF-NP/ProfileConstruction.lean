import ProfileSchedule
import ProfileRouting

/-! Composition at the level of entire fibres. The public target, its
offset, both full cycles and all lengths are chosen before the universal
quantifier over assignments. -/
namespace Count.Profile
open TreeTime Lift

abbrev Fibre (t : Reduction.Target) := Solutions t.table.f physical

namespace Schedule
open Core

variable {a : Net} {L : List a.V} (M : Marks a L)
  (ρ : GraphSlots.Rotation (netGraph M)) (ha : Alternates ρ.next)

def listed (T : Nat) := GraphSlots.cross (Cover.fin T) GraphSAT.positions

abbrev Closed (extra : Nat := 0) :=
  Routing.Normal (core ρ.next) (wiring M.e) (normalize ρ ha) len extra

abbrev sitesOf := siteCover (listed M.T)
abbrev portsOf := portCover (listed M.T)

def anchor : Site (Ed M.T) := .es ((⟨0,M.pos⟩,.left),false) .A

variable {extra : Nat} (w : Closed M ρ ha extra)

noncomputable abbrev partition := w.partition (sitesOf M) (portsOf M) (anchor M)

noncomputable def labelToPart :
    Iso (Decorated a M.r) (partition M ρ ha w).Input :=
  (decoratedIso a M.r M.onto ρ).trans (w.iso (sitesOf M) (portsOf M) (anchor M))

theorem full_genus (y : Decorated a M.r) :
    let z := w.partition (sitesOf M) (portsOf M) (anchor M)
    genus z.C (z.iso.toFun ((w.iso (sitesOf M) (portsOf M) (anchor M)).toFun
      (solution ρ (decorated_zero a M.r M.onto) y))).val =
      z.B (w.K (portsOf M)) M.T L.length + ones a L (wire a M.r y) := by
  let zero := decorated_zero a M.r M.onto
  let m := motion (netGraph M) y.val
  exact Routing.Wiring.genus (r := wiring M.e) (h := len) (u := normalize ρ ha)
    (T := M.T) (k := L.length) (score := ones a L (wire a M.r y)) (t := total M y)
    w (sitesOf M) (portsOf M) (anchor M)
    (solution ρ zero y) (track ρ.next m) (normalized m) (paths ha zero y)
    (xout ha zero y) (normalize_track ha (diagram ρ zero y))
    (normalized_len m) (same_res M.e m) (solution_cost ρ zero y)
    (normalized_cost M y) (total_score M y)

theorem site_limit (w : Closed M ρ ha) :
    (partition M ρ ha w).l.xs.length ≤ 6024*M.T := by
  have hs := w.bound (sitesOf M) (portsOf M) (anchor M)
  have hl : (listed M.T).xs.length = M.T*3 := by
    rw [listed, GraphSlots.cross_length]
    exact congrArg (· * 3) (show (Cover.fin M.T).xs.length = M.T from List.length_ofFn)
  unfold sitesOf portsOf at hs
  rw [sites,ports,hl] at hs
  exact Nat.le_trans hs (by omega)

theorem degree_limit (w : Closed M ρ ha) :
    (partition M ρ ha w).n ≤ 612 * (6024*M.T) * (6024*M.T) := by
  have b := site_limit M ρ ha w
  exact Nat.le_trans (partition M ρ ha w).degree_bound (Nat.mul_le_mul (Nat.mul_le_mul_left 612 b) b)

end Schedule

open Schedule

private theorem package {a : Net} {L : List a.V} (M : Marks a L) {I : Type}
    (z : Partition I) (B : Nat) (e : Iso (Decorated a M.r) z.Input)
    (ok : ∀ y, genus z.C (z.iso.toFun (e.toFun y)).val = B + ones a L (wire a M.r y)) :
    ∃ (t : Reduction.Target) (f : Iso (Decorated a M.r) (Fibre t)),
      t.degree = z.n ∧ ∀ y, genus t.table (f.toFun y).val = B + ones a L (wire a M.r y) :=
  ⟨⟨z.n,z.pos,z.C⟩,e.trans z.iso,rfl,ok⟩

theorem scheduled {a : Net} {L : List a.V} (M : Marks a L)
    (ρ : GraphSlots.Rotation (netGraph M)) (ha : Core.Alternates ρ.next)
    {extra : Nat} (w : Closed M ρ ha extra) :
    let z := partition M ρ ha w
    ∃ (t : Reduction.Target) (e : Iso (Decorated a M.r) (Fibre t)),
      t.degree = z.n ∧ ∀ y, genus t.table (e.toFun y).val =
        z.B (w.K (portsOf M)) M.T L.length + ones a L (wire a M.r y) := by
  refine package M (partition M ρ ha w)
    ((partition M ρ ha w).B (w.K (portsOf M)) M.T L.length)
    (labelToPart M ρ ha w) ?_
  have eq : (labelToPart M ρ ha w).toFun = fun y =>
      (w.iso (sitesOf M) (portsOf M) (anchor M)).toFun
        (Core.solution ρ (Core.decorated_zero a M.r M.onto) y) := rfl
  rw [eq]
  exact full_genus M ρ ha w

/-- All solutions, with no restriction on their cycle structure.
The bound uses the supplied edge count. The choice from marks_exists
uses the original edge list length plus two per mark. -/
theorem construction {a : Net} {L : List a.V} (M : Marks a L) :
    ∃ (t : Reduction.Target) (B : Nat) (e : Iso (Decorated a M.r) (Fibre t)),
      t.degree ≤ 612 * (6024*M.T) * (6024*M.T) ∧
      ∀ y, genus t.table (e.toFun y).val = B + ones a L (wire a M.r y) := by
  obtain ⟨ρ,ha⟩ := Core.alternating_exists (netGraph M) (listed M.T)
  obtain ⟨w⟩ := Routing.normal_exists (Core.good ρ) (sitesOf M) (portsOf M)
    (wiring M.e) (Core.normalize ρ ha) Core.len
  obtain ⟨t,e,eq,ok⟩ := scheduled M ρ ha w
  exact ⟨t,_,e,by rw [eq]; exact degree_limit M ρ ha w,ok⟩

#print axioms scheduled
#print axioms Schedule.full_genus
#print axioms Schedule.degree_limit
#print axioms construction
end Count.Profile
