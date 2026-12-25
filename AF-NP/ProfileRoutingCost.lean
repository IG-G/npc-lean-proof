import ProfileRoutingWiring
import ProfileExtension

/-! The two cycle counts on the extended partition. All terms added
to the cube count of the open core are public. -/
namespace Count.Profile.Routing
open Lift
variable {C P L : Type}

private theorem string_bound (l : Cover P) (len : P → Nat) (h : ∀ i, len i ≤ 6) :
    (stringCover l len).xs.length ≤ 7 * l.xs.length := by
  simp only [stringCover,List.length_flatMap,List.length_map,List.length_finRange]
  generalize l.xs = xs
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have := h p
    omega

namespace Wiring
variable {c : Core C P L} {π : Perm P} {delay : P → Fin 3}
    {extra : Nat} (w : Wiring c π delay extra) (m : Cover C) (l : Cover P) (i : C)

/-- Number of singleton sites plus the two relay cube counts. -/
noncomputable def K := overhead l w.plan w.len

theorem cube_cost (x : Solutions c) {n : Nat} (h : Cost (Inv (cube x.val.f)) n) :
    Cost (Inv (cube ((w.iso m l i).toFun x).val.f)) (w.K l + n) := by
  exact extended_cost l w.plan w.len x.val h

theorem phase_cost (x : Solutions c) (res : P → Fin 3) (track : P → P) (h : P → Nat)
    (paths : ∀ p, Steps (c.xH x.val) (x.val.f (c.headH p)) (track p) (h p))
    (out : ∀ i, ∃ p, Walk (c.xH x.val) i p)
    (timing : ∀ p, Fin.ofNat 3 (h p) + delay (track p) = res p)
    {t : Nat} (cost : Cost ((Route.mk π res).States track) t) :
    Cost (Inv (cube (((w.iso m l i).toFun x).val.f ∘ (w.partition m l i).H.f))) t :=
  (cost.congr (w.phaseIso m l i x res track h paths out timing).symm).congr
    (Count.Profile.phaseIso _).symm

theorem bound (w : Wiring c π delay) (m : Cover C) (l : Cover P) (i : C) :
    (w.partition m l i).l.xs.length ≤ m.xs.length + 23*l.xs.length := by
  change (siteCover m l w.len).xs.length ≤ _
  have s := string_bound (bankCover l) w.len (fun i => (w.bounded i).2)
  simp only [siteCover,domainCover,wideCover,GraphSAT.combine_length,GraphSlots.cross_length]
  rw [show GraphSlots.bits.xs.length = 2 from rfl]
  rw [show (bankCover l).xs.length = l.xs.length + (l.xs.length+l.xs.length) by
    simp only [bankCover,GraphSAT.combine_length]] at s
  omega

#print axioms cube_cost
#print axioms phase_cost
#print axioms bound
end Wiring
end Count.Profile.Routing
