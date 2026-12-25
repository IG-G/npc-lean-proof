import Sides

/-!
Section 188. Recovering a solution of the partition problem together
with the first two green positions and the arrow out of each Z suffices
to recover the entire unrestricted solution.
-/
namespace Lift

open Point

variable {I : Type} {s : Chart I}

/-- Inverse maps in Perm are determined by the forward table. -/
theorem Perm.ext {p q : Perm I} (h : ∀ i, p.f i = q.f i) : p = q := by
  have inv : ∀ i, p.g i = q.g i := by
    intro i
    apply q.inj
    rw [← h, p.right, q.right]
  cases p
  cases q
  simp only [Perm.mk.injEq]
  exact ⟨funext h, funext inv⟩

namespace Weave

/-- All indices are public. The first two equalities specify the first
two tracks from A. The third gives the direct Z-to-D arrow. -/
structure Entries (w : Weave s) (t : Point s → Point s) : Prop where
  first : ∀ i, t (A i) = s.C (Z (w.x.g (w.x.g i)))
  second : ∀ i, t (t (A i)) = s.C (D (w.x.g i))
  black : ∀ i, t (Z i) = D (w.x.f i)

namespace Entries
variable {w : Weave s} {p : Perm (Point s)}
    (e : w.Entries p.f) (pair : ∀ a, s.C a = p.f (p.f (s.backE (p.f a))))

include pair in
private theorem greenStep {a b c : Point s} (ab : p.f a = b) (bc : p.f b = c)
    (g : s.backE b = b) : p.f c = s.C a := by
  rw [pair, ab, g, bc]

include pair in
private theorem whiteStep {a b c : Point s} (ab : p.f a = b) (bc : p.f b = c)
    (f : s.C c = c) : p.f c = s.E a := by
  have h := pair c
  rw [f] at h
  have u : a = s.backE (p.f c) := p.inj (p.inj ((congrArg p.f ab).trans (bc.trans h)))
  rw [u, s.E_backE]

include e pair in
theorem delta (i : I) : p.f (D i) = FA (w.x.f i) 0 s.whitePos := by
  have h := e.second (w.x.f i)
  rw [w.x.left, pair] at h
  have u := p.inj (p.inj h)
  change _ = s.E (A (w.x.f i))
  rw [u, s.E_backE]

-- An entire green row, including the exit from the final GZ point.
include e pair in
theorem greenRow (i : I) (k : Nat) (t : k < s.h i) :
    let z := GZ (s := s) i k (by omega)
    let d := GD (s := s) (w.x.f i) k (by rw [w.same]; exact t)
    let a := GA (s := s) (w.x.f (w.x.f i)) k (by rw [w.same, w.same]; exact t)
    let z' := GZ (s := s) i (k+1) t
    p.f z = d ∧ p.f d = a ∧ p.f a = z' ∧ p.f z' = s.C d := by
  intro z d a z'
  have links : p.f z = d ∧ p.f d = a := by
    induction k with
    | zero =>
      have az := e.first (w.x.f (w.x.f i))
      have ad := e.second (w.x.f (w.x.f i))
      rw [w.x.left, w.x.left] at az
      rw [w.x.left, az] at ad
      exact ⟨ad, greenStep pair az ad rfl⟩
    | succ k ih =>
      have tk : k < s.h i := by omega
      obtain ⟨zd, da⟩ := ih tk
      have az' := greenStep pair zd da rfl
      simp only [Chart.C, dite_eq_left tk] at az'
      have zd' := greenStep pair da az' rfl
      simp only [Chart.C, w.same, dite_eq_left t] at zd'
      have da' := greenStep pair az' zd' rfl
      simp only [Chart.C, w.same, dite_eq_left t] at da'
      exact ⟨zd', da'⟩
  have az' : p.f a = z' := by
    have h := greenStep pair links.1 links.2 rfl
    simpa only [z, z', Chart.C, dite_eq_left t] using h
  exact ⟨links.1, links.2, az', greenStep pair links.2 az' rfl⟩


-- One white row. At k = L−1 the right-hand side is a black A.
include e pair in
theorem whiteRow (i : I) (k : Nat) (t : k < s.L) :
    let a := FA (s := s) (w.x.f (w.x.f i)) k t
    let z := FZ (s := s) i k t
    let d := FD (s := s) (w.x.f i) k t
    p.f a = z ∧ p.f z = d ∧ p.f d = s.E a := by
  intro a z d
  have links : p.f a = z ∧ p.f z = d := by
    induction k with
    | zero =>
      have da := e.delta pair (w.x.f i)
      have az := whiteStep pair (e.black i) da rfl
      exact ⟨az, whiteStep pair da az rfl⟩
    | succ k ih =>
      obtain ⟨az, zd⟩ := ih (by omega)
      have da' := whiteStep pair az zd rfl
      simp only [Chart.E, dite_eq_left t] at da'
      have az' := whiteStep pair zd da' rfl
      simp only [Chart.E, dite_eq_left t] at az'
      have zd' := whiteStep pair da' az' rfl
      simp only [Chart.E, dite_eq_left t] at zd'
      exact ⟨az', zd'⟩
  exact ⟨links.1, links.2, whiteStep pair links.1 links.2 rfl⟩

include e pair in
theorem determined (a : Point s) : p.f a = w.T a := by
  cases a with
  | A i => exact e.first i
  | D i => exact e.delta pair i
  | Z i => exact e.black i
  | GA i k t =>
    have h := (e.greenRow pair (w.x.g (w.x.g i)) k (by simpa using t)).2.2.1
    simpa only [Perm.right, T] using h
  | GD i k t =>
    have h := (e.greenRow pair (w.x.g i) k (by simpa using t)).2.1
    simpa only [Perm.right, T] using h
  | GZ i k t =>
    cases k with
    | zero =>
      have h := (e.greenRow pair i 0 (s.greenPos i)).1
      simpa only [T, dite_eq_left (s.greenPos i)] using h
    | succ k =>
      have h := (e.greenRow pair i k t).2.2.2
      simpa only [T, Chart.C, w.same] using h
  | FA i k t =>
    have h := (e.whiteRow pair (w.x.g (w.x.g i)) k t).1
    simpa only [Perm.right, T] using h
  | FZ i k t => exact (e.whiteRow pair i k t).2.1
  | FD i k t =>
    have h := (e.whiteRow pair (w.x.g i) k t).2.2
    simpa only [Perm.right, Chart.E, T] using h

/-- Recovering the three entry identities for a solution suffices to
recover R itself. No assumptions on its other arrows are needed. -/
theorem reconstruct {R : Perm (Point s)}
    (entries : w.Entries (s.T R).f)
    (eq : ∀ a, s.C a = R.f (R.f (s.X.f (R.f a)))) : R = w.R := by
  apply Perm.ext
  intro x
  have h := w.factor (w.backT x)
  rw [w.T_backT] at h
  have u := entries.determined (s.pairing R eq) (w.backT x)
  rw [w.T_backT] at u
  change R.g (s.C (w.backT x)) = x at u
  rw [h] at u
  exact ((congrArg R.f u.symm).trans (R.right _))

#print axioms greenRow
#print axioms whiteRow
#print axioms reconstruct

end Entries
end Weave
end Lift
