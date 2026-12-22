import ProfileCore

/-! Pair the first and second roles of a vertex in the two directions of
one graph edge. A cyclic order of these pairs gives an alternating order
of all the occurrences of that vertex. -/
namespace Count.Profile.Core
open Completion
open GraphSlots (Directed Occ Rotation vertex cross)
variable {E V : Type} {g : E → Bool → V}

def Alternates (n : Occ E → Occ E) : Prop :=
  ∀ o, (n o).2 = !o.2

-- Start with singleton orbits. Whenever two occurrences at the same
-- vertex lie on different cycles, exchange their successors. This keeps
-- every cycle at one vertex and reduces the number of cycles by one.
private theorem groupCycles {α : Type} (part : α → V) (xs : List α)
    (all : ∀ i, i ∈ xs) {f : α → α} (hf : Bijective f)
    (fixed : ∀ i, part (f i) = part i) :
    ∃ r, Bijective r ∧ (∀ i, part (r i) = part i) ∧
      ∀ i j, part i = part j → Reach r i j := by
  classical
  generalize eq : Completion.cycles f xs = n
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases h : ∃ i j, part i = part j ∧ ¬ Reach f i j
    · obtain ⟨i, j, same, no⟩ := h
      have hg := hf.comp (swapBij i j)
      have count := (joinSwap xs all hf no).count xs all hf hg
      refine ih (Completion.cycles (f ∘ Completion.swap i j) xs) (by omega) hg (fun k => ?_) rfl
      rw [Function.comp_apply, fixed]
      by_cases ki : k = i
      · simpa [ki] using same.symm
      by_cases kj : k = j
      · simpa [kj] using same
      rw [swapOther ki kj]
    · exact ⟨f, hf, fixed, fun i j e => Classical.byContradiction fun p => h ⟨i, j, e, p⟩⟩

def flip (d : Directed E) : Directed E := (d.1,!d.2)

@[simp] theorem flip_flip (d : Directed E) : flip (flip d) = d := by
  simp [flip]

def proceed (r : Directed E → Directed E) : Occ E → Occ E
  | (d,false) => (flip d,true)
  | (d,true) => (r (flip d),false)

private def retreat (s : Directed E → Directed E) : Occ E → Occ E
  | (d,false) => (flip (s d),true)
  | (d,true) => (flip d,false)

private theorem paired {r : Directed E → Directed E} {d e : Directed E} (h : Reach r d e) :
    Reach (proceed r) (d,false) (e,false) := by
  induction h with
  | refl => exact .refl
  | step _ ih => simpa only [proceed,flip_flip] using ih.step.step

theorem alternating_of_grouped (g : E → Bool → V) (r : Directed E → Directed E)
    (hr : Bijective r) (same : ∀ i, g (r i).1 (r i).2 = g i.1 i.2)
    (cycle : ∀ i j, g i.1 i.2 = g j.1 j.2 → Reach r i j) :
    ∃ ρ : Rotation g, Alternates ρ.next ∧ ρ.next = proceed r := by
  obtain ⟨s, left, right⟩ := hr.inverse
  refine ⟨⟨proceed r,retreat s,?_,?_,?_,?_⟩,?_,rfl⟩
  · rintro ⟨d,j⟩
    cases j <;> simp [proceed,retreat,left]
  · rintro ⟨d,j⟩
    cases j <;> simp [proceed,retreat,right]
  · rintro ⟨d,j⟩
    cases j
    · simp [vertex,proceed,flip]
    · simpa [vertex,proceed,flip] using same (flip d)
  · rintro ⟨d,i⟩ ⟨e,j⟩ h
    cases i <;> cases j <;> simp [vertex] at h
    · exact paired (cycle d e h)
    · have h' := (paired (cycle d (flip e) h)).step
      simpa only [proceed,flip_flip] using h'
    · exact Reach.trans (.step .refl) (paired (cycle (r (flip d)) e ((same (flip d)).trans h)))
    · have h' := (paired (cycle (r (flip d)) (flip e) ((same (flip d)).trans h))).step
      apply Reach.trans (.step .refl)
      simpa only [proceed,flip_flip] using h'
  · rintro ⟨d,j⟩
    cases j <;> rfl

theorem alternating_exists (g : E → Bool → V) (edges : Lift.Cover E) :
    ∃ ρ : Rotation g, Alternates ρ.next := by
  let l := cross edges GraphSlots.bits
  obtain ⟨r, hr, same, cycle⟩ :=
    groupCycles (fun d : Directed E => g d.1 d.2) l.xs l.all Bijective.id (fun _ => rfl)
  obtain ⟨ρ,ha,_⟩ := alternating_of_grouped g r hr same cycle
  exact ⟨ρ,ha⟩

#print axioms alternating_exists
end Count.Profile.Core
