import DegreeLabels
import DegreeCycles
import DegreeIso
import DegreeTime

/-! Pad at the partition level before applying the ordinary lift. -/
namespace Count.Pad
open TreeTime Reduction

noncomputable def padded (z y : ChartInput) (rev : Bool) (hz : Ready z) : ChartInput :=
  ⟨Domain z y,key z y,cover z y,GraphSlots.asPerm _ (bijH z y hz),
   GraphSlots.asPerm _ (bijJ z y hz),parts z y rev,.inl z.a,
   List.length_pos_of_mem ((cover z y).all (.inl z.a)),fullHJ z y hz⟩

private def cost (m i : Nat) := 4 + 3 * (100 * m + 4 * i) + 3 * (100 * m)

private theorem degree (z : ChartInput) :
    z.target.degree = (z.l.xs.map (fun i => cost z.l.xs.length (z.parts i))).sum :=
  z.chart.degree z.l

/-- This is equality of the final degrees on Fin, after printing the
permutation tables. The unpadded chart sizes need not agree. -/
theorem equal_degree (z y : ChartInput) (hz : Ready z) (hy : Ready y) :
    (padded z y false hz).target.degree = (padded y z true hy).target.degree := by
  rw [degree,degree]
  have len : (cover z y).xs.length = (cover y z).xs.length := by
    rw [length_cover,length_cover]
    omega
  simp only [padded,len]
  exact weight z y (cost (cover y z).xs.length)

private noncomputable def liftIso (z : ChartInput) (h : Lift.Full z.H.f)
    (b : ∀ i, z.parts i < z.l.xs.length) :
    Iso (Lift.Partitions z.H z.J z.parts) (Lift.Solutions z.target.table.f Lift.physical) := by
  classical
  exact Iso.ofBijective _
    (Lift.numberedBijection z.H z.J z.parts z.l.xs.length z.pos z.l z.a z.full b h)

/-- The map lifts to a bijection of the entire physical fibres.
In particular it also witnesses equivalence of empty fibres. -/
noncomputable def fibreIso (z y : ChartInput) (rev : Bool) (hz : Ready z) (hy : Ready y) :
    Iso (Lift.Solutions z.target.table.f Lift.physical)
      (Lift.Solutions (padded z y rev hz).target.table.f Lift.physical) :=
  let t := padded z y rev hz
  (liftIso z hz.fullH hz.bound).symm.trans
    ((padIso z y rev hz hy t.H t.J rfl rfl).trans
      (liftIso t (fullH z y hz) (bound z y rev hz hy)))

theorem count_preserved (z y : ChartInput) (rev : Bool) (hz : Ready z) (hy : Ready y) :
    multiplicity (printed (padded z y rev hz).target) = multiplicity (printed z.target) := by
  rw [printed,printed,on_target,on_target]
  exact ((printed_size z.target).congr
    ((printedIso z.target).trans (fibreIso z y rev hz hy))).eq

theorem print_padded {X : Type} {e : X → D} (z y : X → ChartInput) (rev : Bool)
    (hz : ∀ x, Ready (z x)) (pz : P e (fun x => (z x).code)) (py : P e (fun x => (y x).code)) :
    P e (fun x => word (printed (padded (z x) (y x) rev (hz x)).target)) := by
  let t (x : X) := padded (z x) (y x) rev (hz x)
  exact Binary.encode_time.pull (fun x => tableEntries (t x).target)
    (print_time t (pad_time z y rev pz py))

#print axioms equal_degree
#print axioms fibreIso
#print axioms count_preserved
#print axioms print_padded
end Count.Pad
