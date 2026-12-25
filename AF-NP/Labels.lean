import Sides

/-!
Physical relabelling for Sections 178 and 189. Starting at a chosen point,
enumerate the inverse physical orbit. Search its finite list for the rank
of each label. This gives a table of C on Fin n independent of any solution.
-/
namespace Lift

variable {I : Type} {n : Nat}

deriving instance DecidableEq for Point

/-- Subtract one modulo n. An input i already implies n is positive. -/
def physical (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

theorem physical_val (i : Fin n) : (physical i).val = (i.val + n - 1) % n := by
  by_cases h : i.val = 0
  · simp [physical, h, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · have e : i.val + n - 1 = i.val - 1 + n := by omega
    simp [physical, h, e, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - 1 < n by omega)]

structure Numbering (p : Perm I) (n : Nat) where
  point : Fin n → I
  rank : I → Fin n
  getRank : ∀ a, point (rank a) = a
  rankGet : ∀ i, rank (point i) = i
  step : ∀ i, p.f (point i) = point (physical i)

namespace Cover

variable (l : Cover I) (p : Perm I) (a : I) (full : Full p.f)

/-- Walk against the arrows, so that a forward arrow subtracts one. -/
def walk : Nat → I
  | 0 => a
  | k+1 => p.g (walk k)

include full l in
private theorem noRepeat {i j : Nat} (lt : i < j) (small : j < l.xs.length) :
    walk p a i ≠ walk p a j := by
  intro eq
  let seen (x : I) := ∃ k, k < j ∧ walk p a k = x
  have closed (x : I) (h : seen x) : seen (p.g x) := by
    obtain ⟨k, hk, rfl⟩ := h
    by_cases next : k+1 < j
    · exact ⟨k+1, next, rfl⟩
    · have e : j = k+1 := by omega
      exact ⟨i, lt, by rw [e] at eq; exact eq⟩
  let xs := List.ofFn (fun k : Fin j => walk p a k.val)
  have covers : l.xs ⊆ xs := by
    intro b _
    obtain ⟨k, hk, e⟩ := full.inverse seen closed a b ⟨0, by omega, rfl⟩
    exact List.mem_ofFn.mpr ⟨⟨k, hk⟩, e⟩
  have bound := l.nodup.length_le_of_subset covers
  simp only [xs, List.length_ofFn] at bound
  omega

def orbitPoint (i : Fin l.xs.length) := walk p a i.val

include full in
theorem orbit_injective : Function.Injective (l.orbitPoint p a) := by
  intro i j eq
  apply Fin.ext
  have lo : ¬ i.val < j.val := fun h => l.noRepeat p a full h j.isLt eq
  have hi : ¬ j.val < i.val := fun h => l.noRepeat p a full h i.isLt eq.symm
  omega

include full in
theorem orbit_all (x : I) : x ∈ List.ofFn (l.orbitPoint p a) := by
  apply Classical.byContradiction
  intro miss
  have nd := List.nodup_cons.mpr ⟨miss, Cover.ofFn (l.orbit_injective p a full)⟩
  have bound := nd.length_le_of_subset (show _ ⊆ l.xs from fun {_} _ => l.all _)
  simp at bound
  omega

include full l in
theorem wrap : walk p a l.xs.length = a := by
  obtain ⟨⟨k, hk⟩, e⟩ := List.mem_ofFn.mp (l.orbit_all p a full (walk p a l.xs.length))
  change walk p a k = _ at e
  cases k with
  | zero => exact e.symm
  | succ k =>
    have last : l.xs.length = l.xs.length - 1 + 1 := by omega
    rw [last, walk, walk] at e
    exact False.elim (l.noRepeat p a full (i := k) (j := l.xs.length - 1)
      (by omega) (by omega) (p.inv.inj e))

include full in
theorem orbit_step (i : Fin l.xs.length) :
    p.f (l.orbitPoint p a i) = l.orbitPoint p a (physical i) := by
  change p.f (walk p a i.val) = walk p a _
  by_cases h : i.val = 0
  · have last : l.xs.length = l.xs.length - 1 + 1 := by omega
    have e := l.wrap p a full
    rw [last, walk] at e
    simp only [h, physical, ↓reduceIte, walk]
    exact (congrArg p.f e.symm).trans (p.right _)
  · change _ = walk p a (if i.val = 0 then _ else _)
    rw [ite_eq_right h]
    conv => lhs; rw [show i.val = i.val - 1 + 1 by omega, walk, p.right]

variable [DecidableEq I]

def number : Numbering p l.xs.length where
  point := l.orbitPoint p a
  rank x := ⟨(List.ofFn (l.orbitPoint p a)).idxOf x, by
    have h := List.idxOf_lt_length_iff.mpr (l.orbit_all p a full x)
    rwa [List.length_ofFn] at h⟩
  getRank x := by
    have e := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (l.orbit_all p a full x))
    rw [List.getElem_ofFn] at e
    exact e
  rankGet i := by
    apply l.orbit_injective p a full
    have e := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
      (l.orbit_all p a full (l.orbitPoint p a i)))
    rw [List.getElem_ofFn] at e
    exact e
  step := l.orbit_step p a full

end Cover

namespace Numbering
variable {p : Perm I} (b : Numbering p n)

def table (q : Perm I) : Perm (Fin n) where
  f i := b.rank (q.f (b.point i))
  g i := b.rank (q.g (b.point i))
  left i := by simp [b.getRank, b.rankGet]
  right i := by simp [b.getRank, b.rankGet]

def restore (q : Perm (Fin n)) : Perm I where
  f i := b.point (q.f (b.rank i))
  g i := b.point (q.g (b.rank i))
  left i := by simp [b.getRank, b.rankGet]
  right i := by simp [b.getRank, b.rankGet]

theorem reads (q : Perm I) (i : Fin n) : b.point ((b.table q).f i) = q.f (b.point i) :=
  b.getRank _

theorem shift (i : Fin n) : (b.table p).f i = physical i := by
  simp [table, b.step, b.rankGet]

theorem recover (q : Perm I) (x : I) : (b.restore (b.table q)).f x = q.f x := by
  simp [restore, table, b.getRank]

theorem reprint (q : Perm (Fin n)) (i : Fin n) : (b.table (b.restore q)).f i = q.f i := by
  simp [restore, table, b.rankGet]

theorem conjugate (C R : Perm I) :
    (∀ a, C.f a = R.f (R.f (p.f (R.f a)))) ↔
      (∀ i, (b.table C).f i =
        (b.table R).f ((b.table R).f (physical ((b.table R).f i)))) := by
  constructor
  · intro h i
    rw [← b.shift]
    simp only [table, b.getRank, h]
  · intro h a
    have e := h (b.rank a)
    rw [← b.shift] at e
    simpa only [table, b.getRank] using congrArg b.point e

theorem equivalent (C : Perm I) :
    (∃ R : Perm I, ∀ a, C.f a = R.f (R.f (p.f (R.f a)))) ↔
    (∃ R : Perm (Fin n), ∀ i, (b.table C).f i = R.f (R.f (physical (R.f i)))) := by
  constructor
  · rintro ⟨R, h⟩
    exact ⟨b.table R, (b.conjugate C R).mp h⟩
  · rintro ⟨R, h⟩
    exact ⟨b.restore R, (b.conjugate C _).mpr (by simpa only [b.reprint] using h)⟩

end Numbering

namespace Chart

/-- Each original label contributes four points plus three short green
widths and three white widths, at most 612m points for the paper's data. -/
theorem degree_bound (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
    (bound : ∀ i, part i < m) (l : Cover I) (len : l.xs.length = m) :
    ((encode H J part m hm).cover l).xs.length ≤ 612 * m * m := by
  let s := encode H J part m hm
  have add (xs : List I) :
      (xs.map (fun i => 4 + 3 * s.h i + 3 * s.L)).sum ≤ 612 * m * xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have one : 4 + 3 * s.h i + 3 * s.L ≤ 612 * m := by
        have := bound i
        simp [s, encode]
        omega
      omega
  rw [degree]
  have e := add l.xs
  rw [len] at e
  exact e

variable [DecidableEq I] (s : Chart I) (l : Cover I) (a : I)
    (hj : Full (fun i => s.H.f (s.J.f i)))

/-- As in verify_tracks.py, put the anchor A at n−1. -/
def numbering : Numbering s.X (s.cover l).xs.length :=
  (s.cover l).number s.X (s.X.g (.A a)) (s.fullX hj)

def output : Perm (Fin (s.cover l).xs.length) :=
  (s.numbering l a hj).table s.target

theorem relabel :
    (∃ R : Perm (Point s), ∀ x, s.C x = R.f (R.f (s.X.f (R.f x)))) ↔
    (∃ R : Perm (Fin (s.cover l).xs.length), ∀ i,
      (s.output l a hj).f i = R.f (R.f (physical (R.f i)))) :=
  (s.numbering l a hj).equivalent s.target

#print axioms degree_bound
#print axioms numbering
#print axioms relabel
#print axioms Numbering.conjugate
#print axioms physical_val
end Chart

end Lift
