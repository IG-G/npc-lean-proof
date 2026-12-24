import Deviation
import TableCheck

/-!
The deviation of a raw table, as Section 8 of the decision paper defines it
for `C` in `Sym_n`: the number of positions `i` at which the entry is
neither `i` nor the successor `i + 1 mod n`. The successor is the inverse
of `physical`, the reference cycle of the table language.

On the printed table this is the chart deviation of `Deviation.lean`
transported through the physical numbering: a position deviates exactly
when the point numbered there is black. The restricted language bounds
the deviation by a rational power of the degree in integer form,
`deviation ^ q <= n ^ p` for `deviation <= n ^ (p / q)`, so no real
exponent occurs.
-/
namespace Reduction
open Lift Lift.Chart Boundary Boundary.Colour

/-- Position `i` deviates when the entry there is neither `i` nor `i + 1 mod n`. -/
def deviates (c : List Nat) (i : Fin c.length) : Bool :=
  decide (c[i.val] ≠ i.val ∧ c[i.val] ≠ (i.val + 1) % c.length)

/-- The number of positions at which the table agrees with neither the
identity nor the successor map. -/
def deviation (c : List Nat) : Nat :=
  ((Lift.Cover.fin c.length).xs.filter (deviates c)).length

/-- The integer form of `deviation c <= n ^ (p / q)` for a table of length `n`. -/
def Within (p q : Nat) (c : List Nat) : Prop := deviation c ^ q ≤ c.length ^ p

/-- Image membership restricted to tables within the deviation bound. -/
def Restricted (p q : Nat) (c : List Nat) : Prop := Member c ∧ Within p q c

instance (p q : Nat) (c : List Nat) : Decidable (Within p q c) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem not_member_nil : ¬Member [] := by
  rintro ⟨n, pos, R, h⟩
  have := congrArg List.length h
  simp at this
  omega

private theorem fin_filter (n : Nat) (p : Nat → Bool) :
    ((Lift.Cover.fin n).xs.filter (fun i => p i.val)).length =
      ((List.range n).filter p).length := by
  have e : (Lift.Cover.fin n).xs.map Fin.val = List.range n := by
    apply List.ext_getElem (by simp [Lift.Cover.fin])
    intro j _ _
    simp [Lift.Cover.fin]
  rw [← e, List.filter_map, List.length_map]
  rfl

/-- The same count without dependent indices. -/
theorem deviation_range (c : List Nat) :
    deviation c = ((List.range c.length).filter (fun j =>
      decide (c[j]? ≠ some j ∧ c[j]? ≠ some ((j + 1) % c.length)))).length := by
  rw [← fin_filter]
  unfold deviation
  congr 1
  apply List.filter_congr
  intro i _
  simp [deviates]

theorem deviation_ofFn {n : Nat} (g : Fin n → Fin n) :
    deviation (List.ofFn (fun i => (g i).val)) =
      ((Lift.Cover.fin n).xs.filter (fun i =>
        decide ((g i).val ≠ i.val ∧ (g i).val ≠ (i.val + 1) % n))).length := by
  rw [deviation_range, List.length_ofFn, ← fin_filter]
  congr 1
  apply List.filter_congr
  intro i _
  simp [i.isLt]

private def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private theorem physical_next {n : Nat} (i : Fin n) : physical (next i) = i := by
  apply Fin.ext
  have := i.isLt
  by_cases h : i.val + 1 < n
  · have e : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt h
    simp [physical, next, e]
  · have e : i.val + 1 = n := by omega
    have z : (i.val + 1) % n = 0 := by rw [e]; exact Nat.mod_self n
    simp [physical, next, z]
    omega

private theorem physical_inj {n : Nat} : Function.Injective (physical (n := n)) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have e := congrArg Fin.val h
  apply Fin.ext
  simp only [physical] at e
  split at e <;> split at e <;> omega

/-- The comparison made by `deviates` is the comparison with the successor
map, the inverse of the reference cycle `physical`. -/
theorem succ_compare {n : Nat} (a b : Fin n) : b.val = (a.val + 1) % n ↔ physical b = a := by
  constructor
  · intro h
    have e : b = next a := Fin.ext h
    rw [e, physical_next]
  · intro h
    have e : b = next a := physical_inj (h.trans (physical_next a).symm)
    rw [e]
    rfl

/-- The deviation of a printed table, stated with the reference cycle:
a position deviates when its entry is neither the position itself nor its
successor on the cycle. -/
theorem deviation_table (t : Target) :
    deviation (tableEntries t) =
      ((Lift.Cover.fin t.degree).xs.filter (fun i =>
        decide (t.table.f i ≠ i ∧ physical (t.table.f i) ≠ i))).length := by
  rw [tableEntries, deviation_ofFn]
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  constructor
  · rintro ⟨ne, nsucc⟩
    exact ⟨fun w => ne (congrArg Fin.val w),
      fun w => nsucc ((succ_compare i (t.table.f i)).mpr w)⟩
  · rintro ⟨ne, nsucc⟩
    exact ⟨fun w => ne (Fin.ext w),
      fun w => nsucc ((succ_compare i (t.table.f i)).mp w)⟩

/-- Counting through a numbering: a bijection between positions and the
elements of a cover preserves the number of elements with a property. -/
theorem count_numbered {A : Type} (l : Cover A) (point : Fin l.xs.length → A)
    (rank : A → Fin l.xs.length) (getRank : ∀ a, point (rank a) = a)
    (rankGet : ∀ i, rank (point i) = i) (t : A → Bool) :
    ((Lift.Cover.fin l.xs.length).xs.filter (fun i => t (point i))).length =
      (l.xs.filter t).length := by
  have inj : Function.Injective point := fun i j h => by
    rw [← rankGet i, h, rankGet]
  have perm : (List.ofFn point).Perm l.xs :=
    (List.perm_ext_iff_of_nodup (Cover.ofFn inj) l.nodup).mpr (fun a =>
      ⟨fun _ => l.all a, fun _ => List.mem_ofFn.mpr ⟨rank a, getRank a⟩⟩)
  have e : List.ofFn point = (Lift.Cover.fin l.xs.length).xs.map point := by
    simp [Lift.Cover.fin, List.map_ofFn]
  rw [← (perm.filter t).length_eq, e, List.filter_map, List.length_map]
  rfl

section
variable {I : Type} {p : Perm I} {n : Nat} (b : Numbering p n)

/-- In a physical numbering the successor position holds the successor point. -/
theorem _root_.Lift.Numbering.point_next (i : Fin n) : b.point (next i) = p.g (b.point i) := by
  have step := b.step (next i)
  rw [physical_next] at step
  rw [← step, p.left]

/-- A position deviates in the printed table exactly when its point deviates. -/
theorem _root_.Lift.Numbering.deviates_iff (q : Perm I) (i : Fin n) :
    ((b.table q).f i).val ≠ i.val ∧ ((b.table q).f i).val ≠ (i.val + 1) % n ↔
      q.f (b.point i) ≠ b.point i ∧ q.f (b.point i) ≠ p.g (b.point i) := by
  have fix : ((b.table q).f i).val = i.val ↔ q.f (b.point i) = b.point i := by
    constructor
    · intro h
      have e : (b.table q).f i = i := Fin.ext h
      rw [← b.reads, e]
    · intro h
      change (b.rank (q.f (b.point i))).val = i.val
      rw [h, b.rankGet]
  have succ : ((b.table q).f i).val = (i.val + 1) % n ↔
      q.f (b.point i) = p.g (b.point i) := by
    rw [← b.point_next]
    constructor
    · intro h
      have e : (b.table q).f i = next i := Fin.ext h
      rw [← b.reads, e]
    · intro h
      change (b.rank (q.f (b.point i))).val = (next i).val
      rw [h, b.rankGet]
  simp only [ne_eq]
  rw [fix, succ]
end

/-- The deviation of the printed table is the number of black points of the
chart, whatever the instance used for the numbering. -/
theorem output_deviation {I : Type} (d : DecidableEq I) (s : Chart I) (l : Cover I) (a : I)
    (hj : Full (fun i => s.H.f (s.J.f i))) :
    deviation (List.ofFn (fun i => ((@Chart.output I d s l a hj).f i).val)) =
      ((s.cover l).xs.filter s.isBlack).length := by
  rw [deviation_ofFn]
  let b := @Chart.numbering I d s l a hj
  rw [← count_numbered (s.cover l) b.point b.rank b.getRank b.rankGet s.isBlack]
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, s.isBlack_iff]
  exact b.deviates_iff s.target i

theorem target_deviation {I : Type} (d : DecidableEq I) (s : Chart I) (l : Cover I) (a : I)
    (hj : Full (fun i => s.H.f (s.J.f i))) (pos : 0 < (s.cover l).xs.length) :
    deviation (tableEntries ⟨_, pos, @Chart.output I d s l a hj⟩) =
      ((s.cover l).xs.filter s.isBlack).length :=
  output_deviation d s l a hj

#print axioms not_member_nil
#print axioms deviation_range
#print axioms deviation_ofFn
#print axioms count_numbered
#print axioms succ_compare
#print axioms deviation_table
#print axioms Lift.Numbering.point_next
#print axioms Lift.Numbering.deviates_iff
#print axioms output_deviation
#print axioms target_deviation
end Reduction
