import DegreeBase

/-!
Preserving the two full cycles when extending a common arrow. The
product traverses the added list two steps at a time. Its two entrances
are exchanged for odd lengths so that both old successors are preserved.
-/
namespace Count.Pad
open TreeTime
open scoped Classical

private noncomputable def undo (z y : ChartInput) (g : z.I → z.I) (flip : Bool) :
    Domain z y → Domain z y
  | .inl i => if i = v z then .inr (.inr ⟨y.l.xs.length - 1,by have := y.pos; omega⟩)
      else .inl (g i)
  | .inr (.inl false) => .inl (u z)
  | .inr (.inl true) => .inr (.inl flip)
  | .inr (.inr i) => if h : 0 < i.val then .inr (.inr ⟨i.val - 1,by omega⟩)
      else .inr (.inl (!flip))

private theorem undo_route (z y : ChartInput) (f : Lift.Perm z.I) (flip : Bool)
    (join : f.f (u z) = v z) (i : Domain z y) :
    undo z y f.g flip (route z y f.f flip i) = i := by
  rcases i with i | (b | i)
  · by_cases eq : i = u z
    · simp [eq,route,undo]
    · have ne : f.f i ≠ v z := fun e => eq (f.inj (e.trans join.symm))
      simp [route,undo,eq,ne]
  · cases b <;> cases flip <;> simp [route,undo]
  · rw [route]
    split
    · simp [undo]
    · have eq : y.l.xs.length - 1 = i.val := by omega
      simp [undo,eq]

private theorem bijRoute (z y : ChartInput) (f : Lift.Perm z.I) (flip : Bool)
    (join : f.f (u z) = v z) : Completion.Bijective (route z y f.f flip) := by
  have inj : Function.Injective (route z y f.f flip) := by
    intro i j e
    simpa only [undo_route z y f flip join] using congrArg (undo z y f.g flip) e
  exact ⟨inj,Completion.onto (cover z y).xs (cover z y).all inj⟩

theorem bijH (z y : ChartInput) (_hz : Ready z) : Completion.Bijective (PH z y) :=
  bijRoute z y z.H false rfl

theorem bijJ (z y : ChartInput) (hz : Ready z) : Completion.Bijective (PJ z y) :=
  bijRoute z y z.J (odd y) hz.join

/-- In a finite permutation, membership in a forward-closed set is
unchanged by one step. It suffices to find the old cycle and prove
that each added point eventually reaches some old point. -/
private theorem liftCycle (z y : ChartInput) (f : Domain z y → Domain z y)
    (inj : Function.Injective f) (r : z.I → z.I) (full : Lift.Full r)
    (paths : ∀ P : Domain z y → Prop, (∀ i, P i ↔ P (f i)) →
      (∀ i, P (.inl i) → P (.inl (r i))) ∧
      (∀ i, ∃ j, P i ↔ P (.inl j))) : Lift.Full f := by
  intro P step a b ha
  have same (i) : P i ↔ P (f i) := by
    refine ⟨step i,fun h => ?_⟩
    obtain ⟨k,hk,e⟩ := Completion.predecessor (cover z y).xs (cover z y).all inj step h
    exact inj e ▸ hk
  obtain ⟨advance,hit⟩ := paths P same
  obtain ⟨i,hi⟩ := hit a
  obtain ⟨j,hj⟩ := hit b
  exact hj.mpr (full (fun k => P (.inl k)) advance i j (hi.mp ha))

private theorem chainH (z y : ChartInput) (P : Domain z y → Prop)
    (same : ∀ i, P i ↔ P (PH z y i)) (i : Fin y.l.xs.length) :
    P (.inr (.inr i)) ↔ P (.inl (v z)) := by
  refine (same _).trans ?_
  rw [PH,route]
  split
  · next lt => exact chainH z y P same ⟨i.val + 1,lt⟩
  · rfl
termination_by y.l.xs.length - i.val
decreasing_by omega

theorem fullH (z y : ChartInput) (hz : Ready z) : Lift.Full (PH z y) := by
  apply liftCycle z y _ (bijH z y hz).1 z.H.f hz.fullH
  intro P same
  have gates (b : Bool) : P (.inr (.inl b)) ↔ P (.inl (v z)) := by
    have last := (same (.inr (.inl true))).trans (chainH z y P same ⟨0,y.pos⟩)
    cases b
    · exact (same _).trans last
    · exact last
  constructor
  · intro i hi
    have e := (same _).mp hi
    rw [PH,route] at e
    split at e
    · subst i
      exact (gates false).mp e
    · exact e
  · rintro (i | b | i)
    · exact ⟨i,Iff.rfl⟩
    · exact ⟨_,gates b⟩
    · exact ⟨_,chainH z y P same i⟩

private def exitAt (z : ChartInput) (b : Bool) : z.I :=
  if b then z.H.f (v z) else v z

private def phase (y : ChartInput) (i : Fin y.l.xs.length) :=
  decide ((y.l.xs.length - i.val) % 2 = 1)

/-- Track both possible entrances to the rest of the chain. Passing
one site exchanges the roles of the two exits. -/
private theorem chainHJ (z y : ChartInput) (hz : Ready z) (P : Domain z y → Prop)
    (same : ∀ i, P i ↔ P (PH z y (PJ z y i))) (i : Fin y.l.xs.length) :
    (P (.inr (.inr i)) ↔ P (.inl (exitAt z (phase y i)))) ∧
    (P (PH z y (.inr (.inr i))) ↔ P (.inl (exitAt z (!(phase y i))))) := by
  have step := same (.inr (.inr i))
  by_cases lt : i.val + 1 < y.l.xs.length
  · let j : Fin y.l.xs.length := ⟨i.val + 1,lt⟩
    obtain ⟨left,right⟩ := chainHJ z y hz P same j
    have toggle : phase y i = !(phase y j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [phase,j,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      omega
    have e : PJ z y (.inr (.inr i)) = .inr (.inr j) := by simp [PJ,route,j,lt]
    have d : PH z y (.inr (.inr i)) = .inr (.inr j) := by simp [PH,route,j,lt]
    rw [e] at step
    rw [d,toggle,Bool.not_not]
    exact ⟨step.trans right,left⟩
  · have last : y.l.xs.length - i.val = 1 := by omega
    have e : PJ z y (.inr (.inr i)) = .inl (v z) := by simp [PJ,route,lt]
    have d : PH z y (.inr (.inr i)) = .inl (v z) := by simp [PH,route,lt]
    have endStep : PH z y (.inl (v z)) = .inl (z.H.f (v z)) := by
      simp [PH,route,Ne.symm hz.apart]
    rw [e,endStep] at step
    rw [d,phase,last]
    exact ⟨step,Iff.rfl⟩
termination_by y.l.xs.length - i.val
decreasing_by omega

private theorem gatesHJ (z y : ChartInput) (hz : Ready z) (P : Domain z y → Prop)
    (same : ∀ i, P i ↔ P (PH z y (PJ z y i))) (b : Bool) :
    P (.inr (.inl b)) ↔ P (.inl (exitAt z b)) := by
  have chain := chainHJ z y hz P same ⟨0,y.pos⟩
  refine (same _).trans ?_
  rw [PJ,route]
  split
  · next h =>
      rw [h]
      exact chain.1
  · next h =>
      have e : b = !(odd y) := by
        cases b <;> cases t : odd y <;> simp [t] at h ⊢
      rw [e]
      exact chain.2

theorem fullHJ (z y : ChartInput) (hz : Ready z) :
    Lift.Full (fun i => PH z y (PJ z y i)) := by
  apply liftCycle z y _ ((bijH z y hz).1.comp (bijJ z y hz).1) _ z.full
  intro P same
  have gates := gatesHJ z y hz P same
  constructor
  · intro i hi
    have step : P (PH z y (PJ z y (.inl i))) := (same _).mp hi
    rw [PJ,route] at step
    split at step
    · subst i
      rw [hz.join]
      exact (gates true).mp step
    · rw [PH,route] at step
      split at step
      · next eq =>
          rw [eq]
          exact (gates false).mp step
      · exact step
  · rintro (i | b | i)
    · exact ⟨i,Iff.rfl⟩
    · exact ⟨_,gates b⟩
    · exact ⟨_,(chainHJ z y hz P same i).1⟩

#print axioms bijH
#print axioms bijJ
#print axioms fullH
#print axioms fullHJ
end Count.Pad
