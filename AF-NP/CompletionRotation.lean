import CompletionTracks
import GraphSlots
import Sides

/-!
Sections 173-177 of alternative-reduction.md. Existence of occurrence
rotations, explicit enumerations and the linear degree bound.
-/
namespace GraphSlots
open Completion FourPositions
variable {E V : Type}

-- Start with singleton orbits. Whenever two occurrences at the same
-- vertex lie on different cycles, exchange their successors. This keeps
-- every cycle at one vertex and reduces the number of cycles by one.
private theorem groupCycles {α : Type} (part : α → V) (xs : List α)
    (all : ∀ i, i ∈ xs) {f : α → α} (hf : Bijective f)
    (fixed : ∀ i, part (f i) = part i) :
    ∃ r, Bijective r ∧ (∀ i, part (r i) = part i) ∧
      ∀ i j, part i = part j → Reach r i j := by
  classical
  generalize eq : cycles f xs = n
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases h : ∃ i j, part i = part j ∧ ¬ Reach f i j
    · obtain ⟨i, j, same, no⟩ := h
      have hg := hf.comp (swapBij i j)
      have count := (joinSwap xs all hf no).count xs all hf hg
      refine ih (cycles (f ∘ swap i j) xs) (by omega) hg (fun k => ?_) rfl
      rw [Function.comp_apply, fixed]
      by_cases ki : k = i
      · simpa [ki] using same.symm
      by_cases kj : k = j
      · simpa [kj] using same
      rw [swapOther ki kj]
    · exact ⟨f, hf, fixed, fun i j e => Classical.byContradiction fun p => h ⟨i, j, e, p⟩⟩

theorem Rotation.exists_ (g : E → Bool → V) (xs : List (Occ E)) (all : ∀ i, i ∈ xs) :
    Nonempty (Rotation g) := by
  obtain ⟨r, hr, same, cycle⟩ := groupCycles (vertex g) xs all Bijective.id (fun _ => rfl)
  obtain ⟨back, left, right⟩ := hr.inverse
  exact ⟨⟨r, back, left, right, same, cycle⟩⟩

#print axioms Rotation.exists_

section Numbering

variable {α β : Type}

open scoped Classical

-- The first site of each part supplies its number. This applies to any
-- part type, including the singleton parts with a middle point.
noncomputable def number (l : Lift.Cover α) (part : α → β) (i : α) : Nat :=
  (l.xs.map part).idxOf (part i)

theorem number_lt (l : Lift.Cover α) (part : α → β) (i : α) :
    number l part i < l.xs.length := by
  have h := List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem (f := part) (l.all i))
  rwa [List.length_map] at h

theorem number_eq (l : Lift.Cover α) (part : α → β) (i j : α) :
    number l part i = number l part j ↔ part i = part j := by
  have atIdx (x : α) :
      (l.xs.map part)[number l part x]'(by simpa using number_lt l part x) = part x :=
    List.getElem_idxOf _
  constructor
  · intro h
    exact (atIdx i).symm.trans (by simpa only [h] using atIdx j)
  · intro e
    unfold number
    rw [e]

#print axioms number_eq
#print axioms number_lt

end Numbering

section Enumeration

variable {α β : Type}

def bits : Lift.Cover Bool :=
  ⟨[false, true], by decide, by intro x; cases x <;> simp⟩

def points : Lift.Cover Point :=
  ⟨[.A, .B, .C, .D], by decide, by intro x; cases x <;> simp⟩

def slots : Lift.Cover Slot :=
  ⟨[.a, .b, .c], by simp, by intro x; cases x <;> simp⟩

def cross (a : Lift.Cover α) (b : Lift.Cover β) : Lift.Cover (α × β) where
  xs := a.xs.flatMap fun i => b.xs.map (Prod.mk i)
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro i _
      exact List.Pairwise.map _ (fun _ _ h e => h (Prod.mk.inj e).2) b.nodup
    · refine List.Pairwise.imp ?_ a.nodup
      intro i j ne x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ne (Prod.mk.inj e).1
  all x := List.mem_flatMap.mpr ⟨x.1, a.all _, List.mem_map.mpr ⟨x.2, b.all _, rfl⟩⟩

theorem cross_length (a : Lift.Cover α) (b : Lift.Cover β) :
    (cross a b).xs.length = a.xs.length * b.xs.length := by
  simp [cross, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem disjointAppend (a : Lift.Cover α) {f : α → β} {ys : List β}
    (inj : Function.Injective f) (outside : ∀ i, f i ∉ ys) (nd : ys.Nodup) :
    (a.xs.map f ++ ys).Nodup := by
  refine List.pairwise_append.mpr
    ⟨List.Pairwise.map _ (fun _ _ h e => h (inj e)) a.nodup, nd, ?_⟩
  intro i hi j hj eq
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
  exact outside x (eq.symm ▸ hj)

def occCover (edges : Lift.Cover E) : Lift.Cover (Occ E) :=
  cross (cross edges bits) bits

def copies (edges : Lift.Cover E) := cross (occCover edges) bits

def portCover (edges : Lift.Cover E) : Lift.Cover (Port E) where
  xs := (cross (occCover edges) points).xs.map (fun x => .prod x.1.1 x.1.2 x.2) ++
       ((cross (cross (copies edges) bits) points).xs.map (fun x => .dup x.1.1 x.1.2 x.2) ++
        [.spare false, .spare true])
  nodup := by
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
        (by intro i; simp) ?_
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
        (by intro i; simp) ?_
    simp
  all p := by
    cases p with
    | prod d k i => exact List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨((d,k),i), (cross _ _).all _, rfl⟩))
    | dup k j i => exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨((k,j),i), (cross _ _).all _, rfl⟩))))
    | spare u => cases u <;> simp

theorem ports (edges : Lift.Cover E) :
    (portCover edges).xs.length = 80 * edges.xs.length + 2 := by
  simp only [portCover, List.length_append, List.length_map, copies, occCover, cross_length]
  simp [bits, points]
  omega

def segment (s : Port E → Bool) (p : Port E) : List (Site s) :=
  if h : s p = false then [.first p, .middle p h, .last p] else [.first p, .last p]

private theorem stringsNodup (a : Lift.Cover (Port E)) (s : Port E → Bool) :
    (a.xs.flatMap (segment s)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    unfold segment
    split <;> simp
  · refine List.Pairwise.imp ?_ a.nodup
    intro i j ne x hx y hy e
    subst y
    unfold segment at hx hy
    split at hx <;> split at hy <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy <;>
      rcases hx with rfl | (rfl | rfl) | rfl <;> simp_all

private theorem stringsLength (xs : List (Port E)) (s : Port E → Bool) :
    (xs.flatMap (segment s)).length ≤ 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    unfold segment at *
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- Each constructor contributes a disjoint list. The middle point of a
short string is excluded, even when every string is short. -/
def siteCover (edges : Lift.Cover E) (s : Port E → Bool) : Lift.Cover (Site s) where
  xs := (cross (cross (cross edges bits) points) points).xs.map (fun x => .prod x.1.1 x.1.2 x.2) ++
       ((cross (cross (copies edges) slots) points).xs.map (fun x => .dup x.1.1 x.1.2 x.2) ++
       ((cross (cross edges bits) points).xs.map (fun x => .es x.1 x.2) ++
       ((cross (copies edges) points).xs.map (fun x => .cs x.1 x.2) ++
        (.spare false :: .spare true :: (portCover edges).xs.flatMap (segment s)))))
  nodup := by
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
      (by intro i; simp [List.mem_flatMap]; intro p _; unfold segment; split <;> simp) ?_
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
      (by intro i; simp [List.mem_flatMap]; intro p _; unfold segment; split <;> simp) ?_
    refine disjointAppend _ (by rintro ⟨d,k⟩ ⟨e,l⟩ h; simpa using h)
      (by intro i; simp [List.mem_flatMap]; intro p _; unfold segment; split <;> simp) ?_
    refine disjointAppend _ (by rintro ⟨d,k⟩ ⟨e,l⟩ h; simpa using h)
      (by intro i; simp [List.mem_flatMap]; intro p _; unfold segment; split <;> simp) ?_
    simp only [List.nodup_cons]
    refine ⟨?_, ?_, stringsNodup _ _⟩
    all_goals simp [List.mem_flatMap]; intro p _; unfold segment; split <;> simp
  all x := by
    simp only [List.mem_append, List.mem_cons]
    cases x with
    | prod d k i => exact .inl (List.mem_map.mpr ⟨((d,k),i), (cross _ _).all _, rfl⟩)
    | dup k j i => exact .inr (.inl (List.mem_map.mpr ⟨((k,j),i), (cross _ _).all _, rfl⟩))
    | es d i => exact .inr (.inr (.inl (List.mem_map.mpr ⟨(d,i), (cross _ _).all _, rfl⟩)))
    | cs k i => exact .inr (.inr (.inr (.inl (List.mem_map.mpr ⟨(k,i), (cross _ _).all _, rfl⟩))))
    | spare u => cases u <;> simp
    | first p | last p | middle p _ =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      exact List.mem_flatMap.mpr ⟨p, (portCover edges).all p, by
        unfold segment; split <;> simp_all⟩

theorem degree_le (edges : Lift.Cover E) (s : Port E → Bool) :
    (siteCover edges s).xs.length ≤ 408 * edges.xs.length + 8 := by
  have bound := stringsLength (portCover edges).xs s
  rw [ports] at bound
  simp only [siteCover, List.length_append, List.length_map, List.length_cons,
    copies, occCover, cross_length]
  simp only [bits, points, slots, List.length_cons, List.length_nil]
  omega

theorem degree_gt (edges : Lift.Cover E) (s : Port E → Bool) :
    1 < (siteCover edges s).xs.length := by
  simp only [siteCover, List.length_append, List.length_cons]
  omega

#print axioms ports
#print axioms degree_le
#print axioms degree_gt

end Enumeration

end GraphSlots
