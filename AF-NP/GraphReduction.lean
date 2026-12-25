import GraphPaths
import GraphColouring
import CompletionRotation

/-!
Section 177. Compose the graph construction and the simultaneous completion.
Input data, including the choices of wiring, are separate from solutions.
Numerical part labels are first positions in the public list of parts.
-/
namespace GraphSlots
open Completion
variable {E V : Type} {g : E → Bool → V} {s : Port E → Bool}
  {α : Type}

theorem liftFullCycle {f : α → α} (h : Full f) : Lift.Full f := by
  intro P step i j hi
  have p := h i j
  induction p with
  | refl => exact hi
  | step _ ih => exact step _ ih

noncomputable def asPerm (f : α → α) (h : Bijective f) : Lift.Perm α where
  f := f
  g y := Classical.choose (h.2 y)
  left i := h.1 (Classical.choose_spec (h.2 (f i)))
  right i := Classical.choose_spec (h.2 i)

/-- All choices used to build the public tables. None depends on a colouring. -/
structure Wiring (g : E → Bool → V) where
  rotation : Rotation g
  wire : Port E → Port E
  short : Port E → Bool
  bij : Bijective wire
  fullH : Full (H (s := short) rotation.next wire)
  fullHJ : Full (H (s := short) rotation.next wire ∘ J rotation.next wire)

namespace Wiring
variable (u : Wiring g)

noncomputable def h : Lift.Perm (Site u.short) :=
  asPerm _ (tables u.rotation u.bij u.short).1

noncomputable def j : Lift.Perm (Site u.short) :=
  asPerm _ (tables u.rotation u.bij u.short).2

theorem full : Lift.Full u.h.f ∧ Lift.Full (fun i => u.h.f (u.j.f i)) :=
  ⟨liftFullCycle u.fullH, liftFullCycle u.fullHJ⟩

theorem correct (l : Lift.Cover (Site u.short)) :
    Colourable g ↔ ∃ x : Lift.Perm (Site u.short),
      (∀ i, number l part (x.f i) = number l part i) ∧
      ∀ i, u.j.f i = x.f (x.f (u.h.f (x.f i))) := by
  rw [graph_iff u.rotation u.bij u.short]
  constructor
  · rintro ⟨x,bx,sol⟩
    exact ⟨asPerm x bx, fun i => (number_eq l part _ _).mpr (sol.parts i),
      fun i => (sol.eq i).symm⟩
  · rintro ⟨x,parts,eq⟩
    exact ⟨x.f, fromInverse x.left x.right, fun i => (number_eq l part _ _).mp (parts i),
      fun i => (eq i).symm⟩

end Wiring


theorem wiring_exists (g : E → Bool → V) (occs : Lift.Cover (Occ E))
    (ps : Lift.Cover (Port E)) (sites : ∀ s : Port E → Bool, Lift.Cover (Site s)) :
    Nonempty (Wiring g) := by
  obtain ⟨ρ⟩ := Rotation.exists_ g occs.xs occs.all
  obtain ⟨w,s,bw,fh,fhj⟩ := completion ρ ps.xs ps.all (fun s => ⟨(sites s).xs,(sites s).all⟩)
  exact ⟨⟨ρ,w,s,bw,fh,fhj⟩⟩

#print axioms Wiring.correct
#print axioms wiring_exists

/-- Choose only public data. This noncomputable selection gives a fixed
output per input. The polynomial running time of a selection algorithm
is outside this theorem. -/
noncomputable def compile (g : E → Bool → V) (edges : Lift.Cover E) : Wiring g :=
  Classical.choice (wiring_exists g (occCover edges) (portCover edges) (siteCover edges))

theorem partition_iff (g : E → Bool → V) (edges : Lift.Cover E) :
    ∃ (s : Port E → Bool) (H J : Lift.Perm (Site s)) (part : Site s → Nat),
      Lift.Full H.f ∧ Lift.Full (fun i => H.f (J.f i)) ∧
      (∀ i, part i < (siteCover edges s).xs.length) ∧
      (Colourable g ↔ ∃ x : Lift.Perm (Site s),
        (∀ i, part (x.f i) = part i) ∧ ∀ i, J.f i = x.f (x.f (H.f (x.f i)))) := by
  let u := compile g edges
  let l := siteCover edges u.short
  exact ⟨u.short,u.h,u.j,number l part,u.full.1,u.full.2,
    number_lt l part,u.correct l⟩

#print axioms partition_iff

end GraphSlots
