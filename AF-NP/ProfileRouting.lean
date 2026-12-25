import ProfileRoutingCost

/-! Simultaneous full cycles and arbitrary routing, including the phase
shift and the bijection on all solutions. An optional public permutation
normalizes the exit names before applying the prescribed route. -/
namespace Count.Profile.Routing
open Lift

variable {C P L : Type}

def budget (r : Route P) (u : Perm P) (h : P → Nat) (p : P) :=
  r.res (u.f p) - Fin.ofNat 3 (h (u.f p))

abbrev Normal (c : Core C P L) (r : Route P) (u : Perm P) (h : P → Nat) (extra : Nat := 0) :=
  Wiring c (r.link.comp u) (budget r u h) extra

theorem normal_exists {c : Core C P L} (ok : Good c) (m : Cover C) (l : Cover P)
    (r : Route P) (u : Perm P) (h : P → Nat) : Nonempty (Normal c r u h) :=
  realize ok m l _ _

namespace Wiring
variable {c : Core C P L} {r : Route P} {u : Perm P} {h : P → Nat}
  {extra : Nat} (w : Normal c r u h extra) (m : Cover C) (l : Cover P) (i : C)
  (x : Solutions c) (track normalized : P → P)
  (paths : ∀ p, Steps (c.xH x.val) (x.val.f (c.headH p)) (track p) (h p))
  (out : ∀ j, ∃ p, Walk (c.xH x.val) j p)
  (rename : ∀ p, u.f (track p) = normalized p)
  (length : ∀ p, h (normalized p) = h p)
  (residue : ∀ p, r.res (normalized p) = r.res p)

include paths out rename length residue in
theorem normal_cost {t : Nat} (cost : Cost (r.States normalized) t) :
    Cost (Inv (cube (((w.iso m l i).toFun x).val.f ∘ (w.partition m l i).H.f))) t := by
  apply w.phase_cost m l i x r.res track h paths out
  · intro p
    rw [budget,rename,length,residue]
    exact (show ∀ a b : Fin 3, a + (b - a) = b by decide) _ _
  · have eq : normalized = u.f ∘ track := funext (fun p => (rename p).symm)
    rw [eq] at cost
    exact cost

include paths out rename length residue in
theorem genus {T k score t : Nat}
    (hx : Cost (Inv (cube x.val.f)) (284*T))
    (hy : Cost (r.States normalized) t)
    (total : t + 12*k + 2*score = 184*T) :
    let z := w.partition m l i
    Count.Profile.genus z.C (z.iso.toFun ((w.iso m l i).toFun x)).val =
      z.B (w.K l) T k + score :=
  (w.partition m l i).genus_cost _ _ _ _ _ (w.cube_cost m l i x hx)
    (w.normal_cost m l i x track normalized paths out rename length residue hy) total

#print axioms normal_cost
#print axioms genus
end Wiring
#print axioms normal_exists
end Count.Profile.Routing
