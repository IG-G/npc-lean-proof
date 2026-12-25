/-
Independent check of boundary saturation in Sections 179-181 of
alternative-reduction.md, Lean 4.36.0, using only the default imports.
C is the target, D is the inverse of E, and t is the permutation T.
Each theorem states its own hypotheses. Completeness.lean composes the reduction.
-/
namespace Boundary

inductive Colour where
  | B | G | F
  deriving DecidableEq, Repr

open Colour

def black (a : Colour) : Int := if a = B then 1 else 0

-- Upper bounds for the green exit at position 0 and the white exit at 3.
def green (a b d : Colour) : Int :=
  if a = G ∧ (b ≠ G ∨ d = B) then 1 else 0

def white (a c d : Colour) : Int :=
  if d = F ∧ (c ≠ F ∨ a = B) then 1 else 0

def pot : Colour → Colour → Colour → Int
  | B, B, B => 7
  | B, B, G => 7
  | B, B, F => 8
  | B, G, B => 5
  | B, G, G => 4
  | B, G, F => 7
  | B, F, B => 7
  | B, F, G => 4
  | B, F, F => 6
  | G, B, B => 4
  | G, B, G => 2
  | G, B, F => 2
  | G, G, B => 2
  | G, G, G => 0
  | G, G, F => 0
  | G, F, B => 0
  | G, F, G => 0
  | G, F, F => 0
  | F, B, B => 5
  | F, B, G => 4
  | F, B, F => 6
  | F, G, B => 0
  | F, G, G => 0
  | F, G, F => 0
  | F, F, B => 4
  | F, F, G => 0
  | F, F, F => 4

-- The eighteen windows remaining after saturation, including BFG triangles.
def tight : Colour → Colour → Colour → Colour → Bool
  | B, B, F, F => true
  | B, F, F, F => true
  | B, F, G, B => true
  | B, G, G, G => true
  | F, B, F, F => true
  | F, B, G, G => true
  | F, F, B, F => true
  | F, F, B, G => true
  | F, F, F, B => true
  | F, F, F, F => true
  | F, G, B, F => true
  | G, B, B, F => true
  | G, B, F, G => true
  | G, B, G, G => true
  | G, G, B, B => true
  | G, G, B, G => true
  | G, G, G, B => true
  | G, G, G, G => true
  | _, _, _, _ => false

def valid (a b c d : Colour) : Prop :=
  (a = B → b = G → d = G) ∧ (d = B → c = F → a = F) ∧
  ((a = d ∧ (a = F ↔ b = G) ∧ (b = F ↔ c = G) ∧ (c = F ↔ d = G)) ∨
   ((a = F → b ≠ G) ∧ (b = F → c ≠ G) ∧ (c = F → d ≠ G) ∧
    (a = G → c ≠ F) ∧ (b = G → d ≠ F)))

set_option maxHeartbeats 1500000 in
theorem window (a b c d : Colour) :
    valid a b c d →
    2 * (green a b d + white a c d - 2 * black a) + pot a b c ≤ pot b c d ∧
    (2 * (green a b d + white a c d - 2 * black a) + pot a b c = pot b c d →
      tight a b c d = true) := by
  unfold valid
  cases a <;> cases b <;> cases c <;> cases d <;> decide

variable {α : Type}

structure Data (α : Type) where
  col : α → Colour
  t : α → α
  C : α → α
  D : α → α
  inj : Function.Injective t
  injD : Function.Injective D
  equation : ∀ i, C i = t (t (D (t i)))
  fixC : ∀ i, col i = F ↔ C i = i
  fixD : ∀ i, col i = G ↔ D i = i
  fromC : ∀ i, col i = B → col (C i) = G
  fromD : ∀ i, col i = B → col (D i) = F

namespace Data

variable (s : Data α)

def step (i : α) := s.t (s.t (s.t i))

theorem cStep (i : α) : s.C i = s.step i ↔ s.col (s.t i) = G := by
  rw [s.equation, s.fixD]
  exact ⟨fun h => s.inj (s.inj h), fun h => congrArg (fun x => s.t (s.t x)) h⟩

theorem dStep (i : α) : s.D (s.step i) = i ↔ s.col (s.t (s.t i)) = F := by
  rw [s.fixC, s.equation]
  exact ⟨fun h => congrArg (fun x => s.t (s.t x)) h, fun h => s.inj (s.inj h)⟩

theorem validAt (i : α) :
    valid (s.col i) (s.col (s.t i)) (s.col (s.t (s.t i))) (s.col (s.step i)) := by
  have pair (x : α) (h : s.step x = x) : s.col x = F ↔ s.col (s.t x) = G := by
    rw [s.fixC, ← s.cStep, h]
  have ordinary (x : α) (h : s.step x ≠ x) :
      (s.col x = F → s.col (s.t x) ≠ G) ∧
      (s.col x = G → s.col (s.t (s.t x)) ≠ F) := by
    constructor
    · exact fun f g => h (((s.cStep x).mpr g).symm.trans ((s.fixC x).mp f))
    · exact fun g f => h (s.injD (((s.dStep x).mpr f).trans ((s.fixD x).mp g).symm))
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [← (s.cStep i).mpr b]
    exact s.fromC i a
  · intro d c
    have h := s.fromD (s.step i) d
    rwa [(s.dStep i).mpr c] at h
  · by_cases h : s.step i = i
    · have h' : s.step (s.t i) = s.t i := congrArg s.t h
      exact Or.inl ⟨congrArg s.col h.symm, pair i h, pair _ h', pair _ (congrArg s.t h')⟩
    · have h' : s.step (s.t i) ≠ s.t i := fun e => h (s.inj e)
      have h'' : s.step (s.t (s.t i)) ≠ s.t (s.t i) := fun e => h' (s.inj e)
      exact Or.inr ⟨(ordinary i h).1, (ordinary _ h').1, (ordinary _ h'').1,
        (ordinary i h).2, (ordinary _ h').2⟩

theorem greenBound (i : α) :
    black (s.col (s.C i)) ≤ green (s.col i) (s.col (s.t i)) (s.col (s.step i)) := by
  by_cases h : s.col (s.C i) = B
  · have g : s.col i = G := by
      cases hi : s.col i with
      | G => rfl
      | B => rw [s.fromC i hi] at h; contradiction
      | F => rw [(s.fixC i).mp hi, hi] at h; contradiction
    have or : s.col (s.t i) ≠ G ∨ s.col (s.step i) = B := by
      by_cases e : s.col (s.t i) = G
      · exact Or.inr (((congrArg s.col ((s.cStep i).mpr e)).symm).trans h)
      · exact Or.inl e
    unfold green black
    rw [ite_eq_left h, ite_eq_left ⟨g, or⟩]
    decide
  · unfold black green
    rw [ite_eq_right h]
    split <;> decide

theorem whiteBound (i : α) :
    black (s.col (s.D (s.step i))) ≤
      white (s.col i) (s.col (s.t (s.t i))) (s.col (s.step i)) := by
  by_cases h : s.col (s.D (s.step i)) = B
  · have f : s.col (s.step i) = F := by
      cases hi : s.col (s.step i) with
      | F => rfl
      | B => rw [s.fromD _ hi] at h; contradiction
      | G => rw [(s.fixD _).mp hi, hi] at h; contradiction
    have or : s.col (s.t (s.t i)) ≠ F ∨ s.col i = B := by
      by_cases e : s.col (s.t (s.t i)) = F
      · exact Or.inr (((congrArg s.col ((s.dStep i).mpr e)).symm).trans h)
      · exact Or.inl e
    unfold white black
    rw [ite_eq_left h, ite_eq_left ⟨f, or⟩]
    decide
  · unfold black white
    rw [ite_eq_right h]
    split <;> decide

def phi (i : α) := pot (s.col i) (s.col (s.t i)) (s.col (s.t (s.t i)))
def b (i : α) := black (s.col i)
def gap (i : α) : Int :=
  s.phi (s.t i) - s.phi i - 2 * (s.b (s.C i) + s.b (s.D (s.step i)) - 2 * s.b i)

def exactAt (i : α) : Prop :=
  tight (s.col i) (s.col (s.t i)) (s.col (s.t (s.t i))) (s.col (s.step i)) = true ∧
  s.b (s.C i) = green (s.col i) (s.col (s.t i)) (s.col (s.step i)) ∧
  s.b (s.D (s.step i)) = white (s.col i) (s.col (s.t (s.t i))) (s.col (s.step i))

theorem estimate (i : α) : 0 ≤ s.gap i ∧ (s.gap i = 0 → s.exactAt i) := by
  have ⟨le, eq⟩ := window _ _ _ _ (s.validAt i)
  have g := s.greenBound i
  have f := s.whiteBound i
  unfold gap exactAt phi b
  unfold step at *
  constructor
  · omega
  · intro h
    exact ⟨eq (by omega), by omega, by omega⟩

private theorem reorder {xs ys : List α} (perm : xs.Perm ys) (g : α → Int) :
    (xs.map g).sum = (ys.map g).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem invariant {xs : List α} {t : α → α} (perm : (xs.map t).Perm xs)
    (g : α → Int) : (xs.map (fun x => g (t x))).sum = (xs.map g).sum := by
  have e := reorder perm g
  rw [List.map_map] at e
  exact e

theorem sumGap (xs : List α) :
    (xs.map s.gap).sum =
      (xs.map (fun i => s.phi (s.t i))).sum - (xs.map s.phi).sum -
      2 * ((xs.map (fun i => s.b (s.C i))).sum +
        (xs.map (fun i => s.b (s.D (s.step i)))).sum - 2 * (xs.map s.b).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, gap]
    omega

theorem equality (xs : List α) (h : (xs.map s.gap).sum = 0) :
    ∀ x ∈ xs, s.exactAt x := by
  have pos (ys : List α) : 0 ≤ (ys.map s.gap).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons]
      exact Int.add_nonneg (s.estimate y).1 ih
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons] at h
    have hx := (s.estimate x).1
    have ht := pos xs
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (s.estimate _).2 (by omega)
    · exact ih (by omega) y hy

-- The list may enumerate any multiset preserved by all three maps.
theorem saturation (xs : List α)
    (ht : (xs.map s.t).Perm xs) (hc : (xs.map s.C).Perm xs)
    (hd : (xs.map s.D).Perm xs) : ∀ i ∈ xs, s.exactAt i := by
  apply s.equality xs
  rw [s.sumGap, invariant ht s.phi, invariant hc s.b]
  have e : (xs.map (fun i => s.b (s.D (s.step i)))).sum = (xs.map s.b).sum := by
    unfold step
    exact (invariant ht (fun i => s.b (s.D (s.t (s.t i))))).trans
      ((invariant ht (fun i => s.b (s.D (s.t i)))).trans
        ((invariant ht (fun i => s.b (s.D i))).trans (invariant hd s.b)))
  rw [e]
  omega

#print axioms saturation

end Data


-- Conversion for Section 179. Here C = R ∘ t and D is the inverse of X ∘ C.
theorem transfer {α : Type} (C R X t D : α → α)
    (fullRange : ∀ i, ∃ j, t j = i)
    (factor : ∀ i, C i = R (t i)) (inj : Function.Injective R)
    (left : ∀ i, D (X (C i)) = i) (right : ∀ i, X (C (D i)) = i) :
    (∀ i, C i = R (R (X (R i)))) ↔ (∀ i, C i = t (t (D (t i)))) := by
  constructor
  · intro eq i
    have ht (x : α) : t x = R (X (R x)) := inj ((factor x).symm.trans (eq x))
    calc
      C i = R (t i) := factor i
      _ = R (X (C (D (t i)))) := congrArg R (right (t i)).symm
      _ = R (X (R (t (D (t i))))) := by rw [factor (D (t i))]
      _ = t (t (D (t i))) := (ht _).symm
  · intro eq i
    have mid (y : α) : R (X (C y)) = t (t y) := by
      obtain ⟨z, hz⟩ := fullRange (X (C y))
      have h := (factor z).symm.trans (eq z)
      rwa [hz, left] at h
    obtain ⟨y, hy⟩ := fullRange i
    rw [factor i, ← hy, ← mid y, factor y]

-- The quantitative tests of Sections 182 and 184, for general spacing L.
theorem noJoin (L m a b width : Nat)
    (margin : 4 * m + 3 < L) (ha : L ≤ a + 1) (hb : L ≤ b + 1)
    (bound : width ≤ L + 4 * m + 1) : width < a + b := by omega

theorem bands (L i j k r s : Nat)
    (hi : L + 4 * i ≥ r) (hj : L + 4 * j ≥ r) (hk : L + 4 * k + 1 ≥ r)
    (hi' : L + 4 * i ≤ r + 1) (hj' : L + 4 * j ≤ r + 1)
    (hk' : L + 4 * k + 1 ≤ r + 1)
    (sum : s = (L + 4 * i) + (L + 4 * j) + (L + 4 * k + 1)) :
    i = j ∧ j = k ∧ r = L + 4 * i ∧ s = 3 * r + 1 := by omega

-- Six black returns after identifying classes. For e on Z, index j
-- denotes the destination. The source index is u (mu j) once p = u⁻¹.
-- The two clauses with p use indices that avoid writing inverse maps.
def Returns {α : Type} (H J u v p q theta mu : α → α) : Prop :=
  (∀ i, u (p i) = i) ∧ (∀ i, v i = u i) ∧
  (∀ i, J (v i) = q (mu (q (theta i)))) ∧
  (∀ i, q i = i) ∧ (∀ i, theta i = p i) ∧
  (∀ i j, p i = mu j → v i = H (v j))

theorem recover {α : Type} (H J u v p q theta mu : α → α) (part : α → Nat)
    (inj : Function.Injective u) (matched : ∀ i, part i = part (u i))
    (h : Returns H J u v p q theta mu) :
    (∀ i, part (p i) = part i) ∧ (∀ i, J i = p (p (H (p i)))) ∧
    (∀ i, mu i = J (u (u i))) := by
  obtain ⟨up, vu, greenZ, qid, th, whiteZ⟩ := h
  have pu (i : α) : p (u i) = i := inj (up (u i))
  have g (i : α) : J (u i) = mu (p i) := by
    simpa only [vu, qid, th] using greenZ i
  have w (i : α) : u (u (mu i)) = H (u i) := by
    simpa only [vu] using whiteZ (u (mu i)) i (pu (mu i))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa only [up] using matched (p i)
  · intro i
    have e := w (p (p i))
    rw [up] at e
    rw [← e, pu, pu]
    simpa only [up] using g (p i)
  · intro i
    simpa only [pu] using (g (u i)).symm

theorem realize {α : Type} (H J u p : α → α)
    (up : ∀ i, u (p i) = i) (pu : ∀ i, p (u i) = i)
    (eq : ∀ i, J i = p (p (H (p i)))) :
    Returns H J u u p id p (fun i => J (u (u i))) := by
  refine ⟨up, fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro i
    simp only [id, up]
  · intro i j h
    have e := congrArg (fun x => u (u x)) h
    simpa only [eq, up, pu] using e

#print axioms transfer
#print axioms noJoin
#print axioms bands
#print axioms recover
#print axioms realize

end Boundary
