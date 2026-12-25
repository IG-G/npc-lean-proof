import ProfilePhysical
import ProfileCost

/-! A bounded partition and its physical table. The output table and
the genus offset depend only on public data. The labels can be the
first indices supplied by the relay closure. -/
namespace Count.Profile
open Lift

structure Partition (I : Type) where
  l : Cover I
  a : I
  H : Perm I
  J : Perm I
  part : I → Nat
  bound : ∀ i, part i < l.xs.length
  fullH : Full H.f
  fullHJ : Full (fun i => H.f (J.f i))

namespace Partition
open scoped Classical
variable {I : Type}

/-- An alternative constructor when the two cycles are expressed
using reachability, as in the routing lemmas. -/
def ofFull (l : Cover I) (a : I) (H J : Perm I) (part : I → Nat)
    (bound : ∀ i, part i < l.xs.length)
    (h : Completion.Full H.f) (hj : Completion.Full (H.f ∘ J.f)) : Partition I :=
  ⟨l,a,H,J,part,bound,GraphSlots.liftFullCycle h,GraphSlots.liftFullCycle hj⟩

variable (z : Partition I)

abbrev Input := Partitions z.H z.J z.part

theorem positive : 0 < z.l.xs.length := List.length_pos_of_mem (z.l.all z.a)

def chart := encode z.H z.J z.part z.l.xs.length z.positive

def n := (z.chart.cover z.l).xs.length

theorem pos : 0 < z.n := List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a))

theorem degree_bound : z.n ≤ 612 * z.l.xs.length * z.l.xs.length :=
  Chart.degree_bound z.H z.J z.part z.l.xs.length z.positive z.bound z.l rfl

noncomputable def C : Perm (Fin z.n) := z.chart.output z.l z.a z.fullHJ

noncomputable def B (K T k : Nat) :=
  offset z.n z.l.xs.length z.chart.L (Completion.cycles z.J.f z.l.xs) K T k

noncomputable def iso : Iso z.Input (Solutions z.C.f physical) :=
  Iso.ofBijective _ (numberedBijection z.H z.J z.part z.l.xs.length z.positive
    z.l z.a z.fullHJ z.bound z.fullH)

theorem genus_eq (x : z.Input) (K T k score : Nat)
    (hx : Completion.cycles (cube x.val.f) z.l.xs = K + 284*T)
    (hy : Completion.cycles (cube (x.val.f ∘ z.H.f)) z.l.xs + 12*k + 2*score = 184*T) :
    genus z.C (z.iso.toFun x).val = z.B K T k + score :=
  numbered_genus z.H z.J z.part z.l.xs.length z.positive x z.l z.a z.fullHJ K T k score hx hy

/-- The two costs can also be supplied by counts of Boolean invariants
of the cubes, without separately computing their cycles. -/
theorem genus_cost (x : z.Input) (K T k score : Nat) {t : Nat}
    (hx : Cost (Inv (cube x.val.f)) (K + 284*T))
    (hy : Cost (Inv (cube (x.val.f ∘ z.H.f))) t) (eq : t + 12*k + 2*score = 184*T) :
    genus z.C (z.iso.toFun x).val = z.B K T k + score := by
  apply z.genus_eq x K T k score
  · have h := x.val.inj
    exact count_of_size _ _ (h.comp (h.comp h)) hx
  · have h := x.val.inj.comp z.H.inj
    have e := count_of_size z.l (cube (x.val.f ∘ z.H.f)) (h.comp (h.comp h)) hy
    rwa [e]

#print axioms iso
#print axioms pos
#print axioms degree_bound
#print axioms genus_eq
#print axioms genus_cost
end Partition
end Count.Profile
