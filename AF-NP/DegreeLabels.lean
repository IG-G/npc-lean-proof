import DegreeBase

/-! The two padded lists of part numbers agree up to reordering.
This controls the degree after the lift, which depends on all site labels. -/
namespace Count.Pad
open TreeTime TapeBridge GraphSlots Reduction

theorem length_cover (z y : ChartInput) :
    (cover z y).xs.length = z.l.xs.length + (2 + y.l.xs.length) := by
  simp [cover,GraphSAT.combine,GraphSlots.bits,Lift.Cover.fin]
  omega

theorem bound (z y : ChartInput) (rev : Bool) (hz : Ready z) (hy : Ready y) :
    ∀ i, parts z y rev i < (cover z y).xs.length := by
  intro i
  rw [length_cover]
  rcases i with i | b | i
  · have := hz.bound i
    cases rev <;> simp only [parts,↓reduceIte,Bool.false_eq_true] <;> omega
  · simp only [parts]
    omega
  · have := hy.bound (y.l.xs.get i)
    cases rev <;> simp only [parts,↓reduceIte,Bool.false_eq_true] <;> omega

private theorem mirror {α : Type} (l : List α) (w : α → Nat) :
    (List.ofFn (@id (Fin l.length))).map (fun i => w (l.get i)) = l.map w := by
  have eq : List.ofFn l.get = l := List.ofFn_getElem
  rw [List.map_ofFn]
  exact (List.map_ofFn (g := w) (f := l.get)).symm.trans (congrArg (List.map w) eq)

/-- Any sum of weights depending only on the part number agrees. -/
theorem weight (z y : ChartInput) (w : Nat → Nat) :
    ((cover z y).xs.map (fun i => w (parts z y false i))).sum =
    ((cover y z).xs.map (fun i => w (parts y z true i))).sum := by
  simp only [cover,GraphSAT.combine,GraphSlots.bits,Lift.Cover.fin,List.map_append,
    List.map_map,Function.comp_def,parts,Bool.false_eq_true,↓reduceIte,
    Nat.zero_add,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [mirror y.l.xs (fun i => w (z.l.xs.length + y.parts i)),
      mirror z.l.xs (fun i => w (z.parts i)),Nat.add_comm y.l.xs.length z.l.xs.length]
  omega

/-- The first two sites on the spare string have distinct singleton
parts, including when the graph has no edges. -/
theorem graph_ready (a : Graph) (w : Wiring a.g) (k : Key (Site w.short)) :
    Ready (a.chart w k) := by
  let p : Port a.E := .spare false
  let l := siteCover a.l w.short
  refine ⟨w.full.1,number_lt l part,rfl,?_,?_,?_⟩
  · change (Site.first p : Site w.short) ≠ second w.short p
    unfold second
    split <;> intro h <;> contradiction
  · intro i h
    have e : part (s := w.short) i = .first p :=
      (number_eq l part i (.first p)).mp h
    change i = Site.first p
    cases i <;> cases e <;> rfl
  · intro i h
    have e := (number_eq l part i (second w.short p)).mp h
    change i = second w.short p
    unfold second at e ⊢
    split at e <;> simp only [*,↓reduceDIte] <;> cases i <;> cases e <;> rfl

/-- Retain the intermediate chart so a polynomial-time transformation
can be inserted before the final numbering. -/
theorem ready_program (a : Bits → Net) (h : P word (fun w => (a w).code)) :
    ∃ z : Bits → ChartInput, (∀ w, Ready (z w)) ∧ P word (fun w => (z w).code) ∧
      ∀ w, multiplicity (printed (z w).target) =
        card (Labellings (a w)) * (6 * 2^exponent (a w)) := by
  let c (w) := formula (a w)
  let g (w) := (c w).graph
  have gen : P word (fun w => (g w).code) :=
    (CNF.graph_uniform c).pull id (formula_time a h)
  obtain ⟨u,hu⟩ := wiring_time g gen
  obtain ⟨k,hk⟩ := chart_time g u gen hu
  refine ⟨fun w => (g w).chart (u w) (k w),fun w => graph_ready _ _ _,hk,?_⟩
  intro w
  rw [printing,printed,multiplicity,Binary.parse_encode]
  exact (table_factor (a w) (u w)).eq

#print axioms weight
#print axioms graph_ready
#print axioms ready_program
end Count.Pad
