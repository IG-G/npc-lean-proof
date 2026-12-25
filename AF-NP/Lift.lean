import Boundary

/-!
The public chart and the forward implication of Sections 178, 186 and 187.
The index type may be arbitrary. All track positions start at zero. The
chart depends only on public data. It contains no partition solution.
-/
namespace Lift

structure Perm (α : Type) where
  f : α → α
  g : α → α
  left : ∀ i, g (f i) = i
  right : ∀ i, f (g i) = i

attribute [simp] Perm.left Perm.right

variable {I : Type}

theorem Perm.inj (p : Perm I) : Function.Injective p.f := by
  intro i j e
  simpa only [p.left] using congrArg p.g e

def Perm.inv (p : Perm I) : Perm I := ⟨p.g, p.f, p.right, p.left⟩

def Perm.comp (p q : Perm I) : Perm I where
  f i := p.f (q.f i)
  g i := q.g (p.g i)
  left i := by simp
  right i := by simp

structure Chart (I : Type) where
  H : Perm I
  J : Perm I
  h : I → Nat
  L : Nat
  greenPos : ∀ i, 0 < h i
  whitePos : 0 < L

inductive Point (s : Chart I) where
  | A (i : I)
  | D (i : I)
  | Z (i : I)
  | GA (i : I) (k : Nat) (hk : k < s.h i)
  | GD (i : I) (k : Nat) (hk : k < s.h i)
  | GZ (i : I) (k : Nat) (hk : k ≤ s.h i)
  | FA (i : I) (k : Nat) (hk : k < s.L)
  | FD (i : I) (k : Nat) (hk : k < s.L)
  | FZ (i : I) (k : Nat) (hk : k < s.L)

open Point
namespace Chart

variable (s : Chart I)

def C : Point s → Point s
  | A i => GA i 0 (s.greenPos i)
  | D i => GD i 0 (s.greenPos i)
  | Z i => GZ i 0 (Nat.zero_le _)
  | GA i k _ => if t : k + 1 < s.h i then GA i (k+1) t else D i
  | GD i k _ => if t : k + 1 < s.h i then GD i (k+1) t else Z i
  | GZ i k _ => if t : k < s.h i then GZ i (k+1) t else A (s.J.f i)
  | f => f

def backC : Point s → Point s
  | A i => GZ (s.J.g i) (s.h (s.J.g i)) (Nat.le_refl _)
  | D i => GA i (s.h i - 1) (by have := s.greenPos i; omega)
  | Z i => GD i (s.h i - 1) (by have := s.greenPos i; omega)
  | GA i 0 _ => A i
  | GD i 0 _ => D i
  | GZ i 0 _ => Z i
  | GA i (k+1) t => GA i k (by omega)
  | GD i (k+1) t => GD i k (by omega)
  | GZ i (k+1) t => GZ i k (by omega)
  | f => f

theorem backC_C (a : Point s) : s.backC (s.C a) = a := by
  cases a with
  | GA i k t | GD i k t =>
    by_cases h : k + 1 < s.h i <;> simp [C, backC, h] <;> omega
  | GZ i k t =>
    by_cases h : k < s.h i <;> simp [C, backC, h] <;> omega
  | _ => rfl

theorem C_backC (a : Point s) : s.C (s.backC a) = a := by
  cases a with
  | D i | Z i =>
    have := s.greenPos i
    simp [C, backC, show s.h i - 1 + 1 = s.h i by omega]
  | GA i k t | GD i k t | GZ i k t =>
    cases k <;> simp [C, backC, t] <;> split <;> first | rfl | omega
  | _ => simp [C, backC]

def E : Point s → Point s
  | A i => FA i 0 s.whitePos
  | D i => FD i 0 s.whitePos
  | Z i => FZ i 0 s.whitePos
  | FA i k _ => if t : k + 1 < s.L then FA i (k+1) t else A i
  | FD i k _ => if t : k + 1 < s.L then FD i (k+1) t else D i
  | FZ i k _ => if t : k + 1 < s.L then FZ i (k+1) t else Z (s.H.g i)
  | g => g

def backE : Point s → Point s
  | A i => FA i (s.L-1) (by have := s.whitePos; omega)
  | D i => FD i (s.L-1) (by have := s.whitePos; omega)
  | Z i => FZ (s.H.f i) (s.L-1) (by have := s.whitePos; omega)
  | FA i 0 _ => A i
  | FD i 0 _ => D i
  | FZ i 0 _ => Z i
  | FA i (k+1) t => FA i k (by omega)
  | FD i (k+1) t => FD i k (by omega)
  | FZ i (k+1) t => FZ i k (by omega)
  | g => g

theorem backE_E (a : Point s) : s.backE (s.E a) = a := by
  cases a with
  | FA i k t | FD i k t | FZ i k t =>
    by_cases h : k + 1 < s.L <;> simp [E, backE, h] <;> omega
  | _ => rfl

theorem E_backE (a : Point s) : s.E (s.backE a) = a := by
  have := s.whitePos
  cases a with
  | FA i k t | FD i k t | FZ i k t =>
    cases k <;> simp [E, backE, t]
  | _ => simp [E, backE, show s.L - 1 + 1 = s.L by omega]

def target : Perm (Point s) := ⟨s.C, s.backC, s.backC_C, s.C_backC⟩
def aux : Perm (Point s) := ⟨s.E, s.backE, s.backE_E, s.E_backE⟩
def X : Perm (Point s) := s.aux.comp s.target.inv

theorem XC (a : Point s) : s.X.f (s.C a) = s.E a := by
  change s.E (s.backC (s.C a)) = _
  rw [s.backC_C]

end Chart

/-- The only extra input needed to interleave the public paths is a
permutation preserving the widths. The equation with J is used later. -/
structure Weave (s : Chart I) where
  x : Perm I
  same : ∀ i, s.h (x.f i) = s.h i

namespace Weave
variable {s : Chart I} (w : Weave s)

@[simp] theorem sameInv (i : I) : s.h (w.x.g i) = s.h i := by
  simpa only [w.x.right] using (w.same (w.x.g i)).symm

/-- Each case advances one place in the interleaving of Section 186.
The two successors between the green and white runs are Z and D. -/
def T : Point s → Point s
  | A i => GZ (w.x.g (w.x.g i)) 0 (Nat.zero_le _)
  | Z i => D (w.x.f i)
  | D i => FA (w.x.f i) 0 s.whitePos
  | GZ i k _ =>
    if t : k < s.h i then GD (w.x.f i) k (by rw [w.same]; exact t)
    else Z (w.x.f i)
  | GD i k t => GA (w.x.f i) k (by rw [w.same]; exact t)
  | GA i k t => GZ (w.x.g (w.x.g i)) (k+1) (by simp; exact t)
  | FA i k t => FZ (w.x.g (w.x.g i)) k t
  | FZ i k t => FD (w.x.f i) k t
  | FD i k _ => if t : k + 1 < s.L then FA (w.x.f i) (k+1) t else A (w.x.f i)

def backT : Point s → Point s
  | A i => FD (w.x.g i) (s.L-1) (by have := s.whitePos; omega)
  | Z i => GZ (w.x.g i) (s.h (w.x.g i)) (Nat.le_refl _)
  | D i => Z (w.x.g i)
  | GZ i 0 _ => A (w.x.f (w.x.f i))
  | GZ i (k+1) t => GA (w.x.f (w.x.f i)) k (by rw [w.same, w.same]; exact t)
  | GD i k t => GZ (w.x.g i) k (by rw [w.sameInv]; omega)
  | GA i k t => GD (w.x.g i) k (by rw [w.sameInv]; exact t)
  | FA i 0 _ => D (w.x.g i)
  | FA i (k+1) t => FD (w.x.g i) k (by omega)
  | FZ i k t => FA (w.x.f (w.x.f i)) k t
  | FD i k t => FZ (w.x.g i) k t

theorem backT_T (a : Point s) : w.backT (w.T a) = a := by
  cases a with
  | GZ i k t =>
    by_cases h : k < s.h i <;> simp [T, backT, h] <;> omega
  | FD i k t =>
    by_cases h : k + 1 < s.L <;> simp [T, backT, h] <;> omega
  | _ => simp [T, backT]

theorem T_backT (a : Point s) : w.T (w.backT a) = a := by
  have := s.whitePos
  cases a with
  | GZ i k t | FA i k t => cases k <;> simp [T, backT, t]
  | GD i k t => simp [T, backT, t]
  | _ => simp [T, backT, show s.L - 1 + 1 = s.L by omega]

def weave : Perm (Point s) := ⟨w.T, w.backT, w.backT_T, w.T_backT⟩


/-- The equation on the entire expanded chart, in the form of Boundary.Data.
Only the last point of a GZ track needs the equation with J. -/
theorem tracks (eq : ∀ i, s.J.f i = w.x.f (w.x.f (s.H.f (w.x.f i))))
    (a : Point s) : s.C a = w.T (w.T (s.backE (w.T a))) := by
  have := s.whitePos
  have last : ¬ s.L - 1 + 1 < s.L := by omega
  cases a with
  | A i | D i | Z i => simp [Chart.C, T, Chart.backE, s.greenPos, last]
  | GA i k t | GD i k t =>
    by_cases h : k + 1 < s.h i <;> simp [Chart.C, T, Chart.backE, h]
  | GZ i k t =>
    by_cases h : k < s.h i <;> simp [Chart.C, T, Chart.backE, h, last, eq]
  | FA i k t | FZ i k t =>
    cases k <;> simp [Chart.C, T, Chart.backE, t]
  | FD i k t =>
    by_cases h : k + 1 < s.L <;> simp [Chart.C, T, Chart.backE, h] <;> omega

/-- R = C T⁻¹. -/
def R := s.target.comp w.weave.inv

theorem factor (a : Point s) : s.C a = w.R.f (w.T a) := by
  change _ = s.C (w.backT (w.T a))
  rw [w.backT_T]

theorem solves (eq : ∀ i, s.J.f i = w.x.f (w.x.f (s.H.f (w.x.f i))))
    (a : Point s) : s.C a = w.R.f (w.R.f (s.X.f (w.R.f a))) := by
  refine (Boundary.transfer s.C w.R.f s.X.f w.T s.backE
    (fun i => ⟨_, w.T_backT i⟩) w.factor w.R.inj ?_ ?_).mpr (w.tracks eq) a
  · intro i
    rw [s.XC, s.backE_E]
  · intro i
    rw [s.XC, s.E_backE]

/-- A lifted R determines x already from the black arrows T Zᵢ = Dₓ₍ᵢ₎. -/
theorem faithful (v : Weave s) (sameR : ∀ a, w.R.f a = v.R.f a) :
    ∀ i, w.x.f i = v.x.f i := by
  intro i
  have h := (w.factor (Z i)).symm.trans (v.factor (Z i))
  rw [sameR] at h
  exact Point.D.inj (v.R.inj h)

end Weave


/-- A full cycle is a permutation for which any forward-closed predicate
holding at one point holds at any other point. -/
def Full (f : I → I) : Prop :=
  ∀ P : I → Prop, (∀ a, P a → P (f a)) → ∀ a b, P a → P b

theorem Full.inverse {p : Perm I} (h : Full p.f) : Full p.g := by
  intro P step a b
  apply h (fun i => P i → P b) _ b a (fun x => x)
  intro i hi hx
  apply hi
  simpa only [p.left] using step _ hx

namespace Chart

/-- Tracking a forward-closed predicate along one subdivided arrow.
Each intermediate point is reached from the start and leads to the end. -/
private def Segment (b e : Prop) {n : Nat} (q : ∀ k, k < n → Prop) : Prop :=
  (b → e) ∧ ∀ k t, (b → q k t) ∧ (q k t → e)

private theorem climb {n : Nat} (q : ∀ k, k < n → Prop)
    (step : ∀ k t, q k (by omega) → q (k+1) t)
    {i j : Nat} (le : i ≤ j) (tj : j < n) : q i (by omega) → q j tj := by
  induction le with
  | refl => exact id
  | step h ih => exact fun x => step _ tj (ih (by omega) x)

private theorem descend {n : Nat} (q : ∀ k, k < n → Prop)
    (step : ∀ k t, q (k+1) t → q k (by omega))
    {i j : Nat} (le : i ≤ j) (tj : j < n) : q j tj → q i (by omega) := by
  induction le with
  | refl => exact id
  | step h ih => exact fun x => ih (by omega) (step _ tj x)

private theorem forward {b e : Prop} {n : Nat} (hn : 0 < n)
    (q : ∀ k, k < n → Prop) (first : b → q 0 hn)
    (step : ∀ k t, q k (by omega) → q (k+1) t)
    (last : q (n-1) (by omega) → e) : Segment b e q := by
  have up (k : Nat) (t : k < n) (x : b) := climb q step (Nat.zero_le k) t (first x)
  exact ⟨fun x => last (up _ _ x), fun _ _ => ⟨up _ _,
    fun x => last (climb q step (by omega) _ x)⟩⟩

private theorem backward {b e : Prop} {n : Nat} (hn : 0 < n)
    (q : ∀ k, k < n → Prop) (first : q 0 hn → e)
    (step : ∀ k t, q (k+1) t → q k (by omega))
    (last : b → q (n-1) (by omega)) : Segment b e q := by
  have down (k : Nat) (t : k < n) (x : b) : q k t :=
    descend q step (by omega) _ (last x)
  exact ⟨fun x => first (down _ _ x), fun k _ => ⟨down _ _,
    fun x => first (descend q step (Nat.zero_le k) _ x)⟩⟩


private def Bridge (b e : Prop) {n m : Nat}
    (green : ∀ k, k < n → Prop) (white : ∀ k, k < m → Prop) : Prop :=
  Segment b e green ∧ Segment b e white

private theorem bridge {b e : Prop} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (green : ∀ k, k < n → Prop) (white : ∀ k, k < m → Prop)
    (join : green 0 hn → white 0 hm)
    (gstep : ∀ k t, green (k+1) t → green k (by omega))
    (enter : b → green (n-1) (by omega))
    (wstep : ∀ k t, white k (by omega) → white (k+1) t)
    (exit : white (m-1) (by omega) → e) : Bridge b e green white := by
  have g : Segment b (white 0 hm) green := backward hn green join gstep enter
  have f : Segment (white 0 hm) e white := forward hm white id wstep exit
  exact ⟨backward hn green (fun x => f.1 (join x)) gstep enter,
    forward hm white g.1 wstep exit⟩

variable (s : Chart I)

/-- Section 178, including the inserted paths. In the proof, move is the
rule from C(a) to E(a), a single step of X. The three bridges are the
arrows of e c⁻¹, subdivided into the green and white tracks. -/
theorem fullX (h : Full (fun i => s.H.f (s.J.f i))) : Full s.X.f := by
  intro P step a b ha
  have move (t : Point s) (ht : P (s.C t)) : P (s.E t) := by
    simpa only [s.XC] using step _ ht
  have hl := s.whitePos
  have wl : ¬ s.L - 1 + 1 < s.L := by omega
  have ba (i : I) : Bridge (P (D i)) (P (A i))
      (fun k t => P (GA i k t)) (fun k t => P (FA i k t)) := by
    have := s.greenPos i
    apply bridge (s.greenPos i) s.whitePos _ _ (move (A i))
    · intro k t
      simpa only [C, E, dite_eq_left t] using move (GA i k (by omega))
    · simpa only [C, E, dite_eq_right (show ¬ s.h i - 1 + 1 < s.h i by omega)] using
        move (GA i (s.h i - 1) (by omega))
    · intro k t
      simpa only [C, E, dite_eq_left t] using move (FA i k (by omega))
    · simpa only [C, E, dite_eq_right wl] using move (FA i (s.L-1) (by omega))
  have bd (i : I) : Bridge (P (Z i)) (P (D i))
      (fun k t => P (GD i k t)) (fun k t => P (FD i k t)) := by
    have := s.greenPos i
    apply bridge (s.greenPos i) s.whitePos _ _ (move (D i))
    · intro k t
      simpa only [C, E, dite_eq_left t] using move (GD i k (by omega))
    · simpa only [C, E, dite_eq_right (show ¬ s.h i - 1 + 1 < s.h i by omega)] using
        move (GD i (s.h i - 1) (by omega))
    · intro k t
      simpa only [C, E, dite_eq_left t] using move (FD i k (by omega))
    · simpa only [C, E, dite_eq_right wl] using move (FD i (s.L-1) (by omega))
  have bz (i : I) : Bridge (P (A (s.J.f i))) (P (Z (s.H.g i)))
      (n := s.h i + 1) (fun k t => P (GZ i k (by omega))) (fun k t => P (FZ i k t)) := by
    apply bridge (Nat.succ_pos _) s.whitePos _ _ (move (Z i))
    · intro k t
      simpa only [C, E, dite_eq_left (show k < s.h i by omega)] using move (GZ i k (by omega))
    · simpa [C, E] using move (GZ i (s.h i) (Nat.le_refl _))
    · intro k t
      simpa only [C, E, dite_eq_left t] using move (FZ i k (by omega))
    · simpa only [C, E, dite_eq_right wl] using move (FZ i (s.L-1) (by omega))
  have az (i : I) (x : P (A i)) : P (Z (s.H.g (s.J.g i))) :=
    (bz _).1.1 (by simpa only [Perm.right] using x)
  have dz (i : I) (x : P (D i)) := az i ((ba i).1.1 x)
  obtain ⟨i, hi⟩ : ∃ i, P (Z i) := by
    cases a with
    | A i => exact ⟨_, az i ha⟩
    | D i => exact ⟨_, dz i ha⟩
    | Z i => exact ⟨_, ha⟩
    | GA i k t => exact ⟨_, az i (((ba i).1.2 k t).2 ha)⟩
    | FA i k t => exact ⟨_, az i (((ba i).2.2 k t).2 ha)⟩
    | GD i k t => exact ⟨_, dz i (((bd i).1.2 k t).2 ha)⟩
    | FD i k t => exact ⟨_, dz i (((bd i).2.2 k t).2 ha)⟩
    | GZ i k t => exact ⟨_, ((bz i).1.2 k (by omega)).2 ha⟩
    | FZ i k t => exact ⟨_, ((bz i).2.2 k t).2 ha⟩
  have hz (j : I) : P (Z j) := by
    have inv := Full.inverse (p := s.H.comp s.J) h
    have step' (l : I) (x : P (Z (s.H.g l))) := dz _ ((bd _).1.1 x)
    have h' := inv (fun l => P (Z (s.H.g l))) step' (s.H.f i) (s.H.f j)
    simpa [hi] using h'
  have hd (j : I) := (bd j).1.1 (hz j)
  have ha' (j : I) := (ba j).1.1 (hd j)
  cases b with
  | A j => exact ha' j
  | D j => exact hd j
  | Z j => exact hz j
  | GA j k t => exact ((ba j).1.2 k t).1 (hd j)
  | FA j k t => exact ((ba j).2.2 k t).1 (hd j)
  | GD j k t => exact ((bd j).1.2 k t).1 (hz j)
  | FD j k t => exact ((bd j).2.2 k t).1 (hz j)
  | GZ j k t => exact ((bz j).1.2 k (by omega)).1 (ha' _)
  | FZ j k t => exact ((bz j).2.2 k t).1 (ha' _)

#print axioms fullX

end Chart


/-- The public widths of Section 178, with no bound on the number of parts
needed for the forward implication. -/
def encode (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m) : Chart I where
  H := H
  J := J
  h i := 100 * m + 4 * part i
  L := 100 * m
  greenPos _ := by omega
  whitePos := by omega

theorem forward (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
    (hj : Full (fun i => H.f (J.f i))) (x : Perm I)
    (same : ∀ i, part (x.f i) = part i)
    (eq : ∀ i, J.f i = x.f (x.f (H.f (x.f i)))) :
    let s := encode H J part m hm
    Full s.X.f ∧ ∃ R : Perm (Point s), ∀ a, s.C a = R.f (R.f (s.X.f (R.f a))) := by
  let s := encode H J part m hm
  let w : Weave s := ⟨x, fun i => by simp [s, encode, same]⟩
  exact ⟨s.fullX hj, w.R, w.solves eq⟩

#print axioms Weave.tracks
#print axioms Weave.solves
#print axioms Weave.faithful
#print axioms forward

end Lift
