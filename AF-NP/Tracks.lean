import Boundary

/-! Section 182 for either orientation. No run decomposition is assumed.
The colours are exchanged when passing to the reverse orientation.
The public functions len and dest record the number of remaining
green points (including the current one) and the next black point.
-/
namespace Tracks

open Boundary Boundary.Colour

structure Side (α : Type) where
  col : α → Colour
  t : α → α
  C : α → α
  len : α → Nat
  dest : α → α
  L : Nat
  M : Nat
  large : 2 ≤ L
  margin : M + 1 < 2 * L
  onto : Function.Surjective t
  inj : Function.Injective t
  pred : Function.Surjective C
  fixed : ∀ i, col i = F → C i = i
  high : ∀ i, len i ≤ M
  first : ∀ i, col i = B → L ≤ len (C i)
  hit : ∀ i, col i = B → len i = 0 ∧ dest i = i
  step : ∀ i, col i = G → len i = len (C i) + 1 ∧ dest i = dest (C i)
  law : ∀ i, col (t i) = G → C i = t (t (t i))
  last : ∀ i, col i = G → col (t i) = B → col (C i) = B
  win : ∀ i, tight (col i) (col (t i)) (col (t (t i))) (col (t (t (t i)))) = true

variable {α : Type}

namespace Side
variable (s : Side α)

theorem greenPred {i : α} (g : s.col i = G) (small : s.len i < s.L) :
    ∃ y, s.col (s.t y) = G ∧ s.t (s.t (s.t y)) = i := by
  obtain ⟨y, rfl⟩ := s.pred i
  have gy : s.col y = G := by
    cases h : s.col y with
    | G => rfl
    | B => exact False.elim ((Nat.not_lt_of_ge (s.first _ h)) small)
    | F => rw [s.fixed y h, h] at g; contradiction
  have gy' : s.col (s.t y) = G := by
    cases h : s.col (s.t y) with
    | G => rfl
    | B => rw [s.last _ gy h] at g; contradiction
    | F => have w := s.win y; simp [gy, h, tight] at w
  exact ⟨y, gy', (s.law y gy').symm⟩

theorem noFG {i : α} (f : s.col i = F) (g : s.col (s.t i) = G) : False := by
  have w := s.win i
  have b : s.col (s.t (s.t i)) = B := by
    cases h : s.col (s.t (s.t i)) <;> first | rfl | simp [tight, f, g, h] at w
  have e := (s.step _ g).1
  rw [(s.hit _ (s.last _ g b)).1] at e
  have := s.large
  obtain ⟨y, gy, hy⟩ := s.greenPred g (by omega)
  have f' : s.col (s.t (s.t y)) = F := by rw [s.inj hy, f]
  have v := s.win (s.t y)
  simp [tight, gy, f'] at v

theorem longSecond {i : α} (b : s.col i = B) (g : s.col (s.t (s.t i)) = G) :
    s.L ≤ s.len (s.t (s.t i)) := by
  apply Nat.le_of_not_gt
  intro lo
  obtain ⟨y, gy, hy⟩ := s.greenPred g (by omega)
  rw [s.inj (s.inj hy), b] at gy
  contradiction

def Triple (i : α) : Prop :=
  s.col i = G ∧ s.col (s.t i) = G ∧ s.col (s.t (s.t i)) = G

theorem start {i : α} (b : s.col i = B) (g : s.col (s.t i) = G) :
    s.Triple (s.t i) ∧ s.L ≤ s.len (s.t (s.t i)) ∧ s.L ≤ s.len (s.t (s.t (s.t i))) := by
  have w := s.win i
  have gg : s.col (s.t (s.t i)) = G ∧ s.col (s.t (s.t (s.t i))) = G := by
    cases h : s.col (s.t (s.t i)) <;> cases k : s.col (s.t (s.t (s.t i))) <;>
      simp_all only [tight, Bool.false_eq_true, and_self]
  exact ⟨⟨g, gg⟩, s.longSecond b gg.1, by rw [← s.law i g]; exact s.first _ b⟩

def Sum (i : α) := s.len i + s.len (s.t i) + s.len (s.t (s.t i))

theorem move {i : α} (h : s.Triple i) :
    s.len i = s.len (s.t (s.t (s.t i))) + 1 ∧
    s.dest i = s.dest (s.t (s.t (s.t i))) ∧ s.Sum (s.t i) < s.Sum i := by
  have e := s.step i h.1
  rw [s.law _ h.2.1] at e
  exact ⟨e.1, e.2, by unfold Sum; omega⟩

theorem split {i : α} (h : s.Triple i) :
    s.Triple (s.t i) ∨ s.col (s.t (s.t (s.t i))) = B := by
  have w := s.win i
  obtain ⟨a,b,c⟩ := h
  cases k : s.col (s.t (s.t (s.t i))) with
  | G => exact .inl ⟨b,c,k⟩
  | B => exact .inr rfl
  | F => simp [tight, a,b,c,k] at w

theorem terminal {i : α} (h : s.Triple i) (b : s.col (s.t (s.t (s.t i))) = B) :
    s.len i = 1 ∧ s.len (s.t (s.t i)) = 1 := by
  have a := (s.move h).1
  rw [(s.hit _ b).1] at a
  have c := (s.step _ h.2.2).1
  rw [(s.hit _ (s.last _ h.2.2 b)).1] at c
  exact ⟨a,c⟩

-- In a triple there cannot be just one short track.
def Lower (a b c : Nat) : Prop :=
  (b ≤ a ∨ c ≤ a) ∧ (a ≤ b+1 ∨ c ≤ b) ∧ (a ≤ c+1 ∨ b ≤ c+1)

theorem lower (i : α) (h : s.Triple i) :
    Lower (s.len i) (s.len (s.t i)) (s.len (s.t (s.t i))) := by
  obtain ⟨le, _, dec⟩ := s.move h
  rcases s.split h with more | done
  · have ih := lower _ more
    unfold Lower at *
    omega
  · have := s.terminal h done
    unfold Lower
    omega
termination_by s.Sum i

theorem longFirst {i : α} (b : s.col i = B) (g : s.col (s.t i) = G) :
    s.L ≤ s.len (s.t i) := by
  obtain ⟨tri, b2, b3⟩ := s.start b g
  have := (s.lower _ tri).1
  omega

def Balanced (a b c : Nat) : Prop := c ≤ b ∧ b ≤ a ∧ a ≤ c+1

def Jump (L a b c : Nat) : Prop :=
  (b ≥ a+L ∧ c=a) ∨ (a=b+1 ∧ c ≥ b+L) ∨ (b=c+1 ∧ a ≥ c+L+1)

theorem pattern (i : α) (h : s.Triple i) :
    Balanced (s.len i) (s.len (s.t i)) (s.len (s.t (s.t i))) ∨
    Jump s.L (s.len i) (s.len (s.t i)) (s.len (s.t (s.t i))) := by
  obtain ⟨le, _, dec⟩ := s.move h
  rcases s.split h with more | done
  · have ih := pattern _ more
    unfold Balanced Jump at *
    omega
  · have := s.terminal h done
    have e := (s.step _ h.2.1).1
    rw [s.law _ h.2.2] at e
    have w := s.win (s.t i)
    cases k : s.col (s.t (s.t (s.t (s.t i)))) with
    | G =>
      have lo := s.longFirst done k
      unfold Balanced Jump
      omega
    | B =>
      have zero := (s.hit _ k).1
      unfold Balanced Jump
      omega
    | F => simp [tight, h.2.1,h.2.2,done,k] at w
termination_by s.Sum i

-- A jump persists backwards. At the start every length is in [L,M],
-- and therefore no jump is possible there or anywhere in the run.
theorem balanced (i : α) (h : s.Triple i) :
    Balanced (s.len i) (s.len (s.t i)) (s.len (s.t (s.t i))) := by
  obtain ⟨y, eq⟩ := s.onto i
  cases b : s.col y with
  | F => exact False.elim (s.noFG b (eq.symm ▸ h.1))
  | B =>
    have g : s.col (s.t y) = G := eq.symm ▸ h.1
    have a1 := s.longFirst b g
    obtain ⟨_, a2, a3⟩ := s.start b g
    rw [eq] at a1 a2 a3
    rcases s.pattern i h with ok | jump
    · exact ok
    · have h1 := s.high i
      have h2 := s.high (s.t i)
      have h3 := s.high (s.t (s.t i))
      have sep := s.margin
      unfold Jump at jump
      omega
  | G =>
    have prev : s.Triple y := ⟨b, by rw [eq]; exact h.1, by rw [eq]; exact h.2.1⟩
    obtain ⟨le, _, dec⟩ := s.move prev
    rw [eq] at dec le
    have ih := balanced y prev
    unfold Balanced at *
    rw [eq] at ih
    omega
termination_by 3 * s.M - s.Sum i
decreasing_by
  have h1 := s.high i
  have h2 := s.high (s.t i)
  have h3 := s.high (s.t (s.t i))
  have hy := s.high y
  unfold Sum at *
  rw [eq] at dec ⊢
  omega

-- A green-black-green passage would be the prohibited jump.
theorem noGBG {i : α} (g : s.col i = G) (b : s.col (s.t i) = B)
    (g' : s.col (s.t (s.t i)) = G) : False := by
  obtain ⟨j,rfl⟩ := s.onto i
  have gj : s.col j = G := by
    have w := s.win j
    cases h : s.col j with
    | G => rfl
    | F => exact False.elim (s.noFG h g)
    | B => simp [tight,h,g,b] at w
  obtain ⟨k,rfl⟩ := s.onto j
  have gk : s.col k = G := by
    have w := s.win k
    cases h : s.col k with
    | G => rfl
    | F => exact False.elim (s.noFG h gj)
    | B => simp [tight,h,gj,g,b] at w
  have h : s.Triple k := ⟨gk, gj, g⟩
  have low := s.longFirst b g'
  have e := (s.step _ gj).1
  rw [s.law _ g] at e
  have hi := (s.balanced k h).2.1
  have one := (s.terminal h b).1
  have := s.large
  omega

theorem afterLast {i : α} (g : s.col i = G) (b : s.col (s.t i) = B) :
    s.col (s.t (s.t i)) = B ∧ s.col (s.t (s.t (s.t i))) = F := by
  have w := s.win i
  have h : s.col (s.t (s.t i)) ≠ G := s.noGBG g b
  have fg : s.col (s.t (s.t i)) = F → s.col (s.t (s.t (s.t i))) = G → False := s.noFG
  cases u : s.col (s.t (s.t i)) <;> cases v : s.col (s.t (s.t (s.t i))) <;>
    first | exact False.elim (h u) | exact False.elim (fg u v) | simp_all [tight]

-- When a triple starts at i, its distinct ends are a cyclic rearrangement
-- of (t g, t² g, C g), where g is the last green point of that run.
def Ends (a b c : Nat) (u v w g : α) : Prop :=
  (a=b ∧ b=c ∧ u=s.t g ∧ v=s.t (s.t g) ∧ w=s.C g) ∨
  (a=b+1 ∧ b=c ∧ u=s.C g ∧ v=s.t g ∧ w=s.t (s.t g)) ∨
  (a=b ∧ b=c+1 ∧ u=s.t (s.t g) ∧ v=s.C g ∧ w=s.t g)

theorem finish (i : α) (h : s.Triple i) :
    ∃ g, s.col g = G ∧ s.col (s.t g) = B ∧
      s.Ends (s.len i) (s.len (s.t i)) (s.len (s.t (s.t i)))
        (s.dest i) (s.dest (s.t i)) (s.dest (s.t (s.t i))) g := by
  obtain ⟨le, de, dec⟩ := s.move h
  rcases s.split h with more | done
  · obtain ⟨g, hg, gb, e⟩ := finish (s.t i) more
    refine ⟨g, hg, gb, ?_⟩
    rcases e with ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩
    · exact .inr (.inl ⟨by omega, a, de.trans e, c, d⟩)
    · exact .inr (.inr ⟨by omega, a, de.trans e, c, d⟩)
    · exact .inl ⟨by omega, a, de.trans e, c, d⟩
  · have one := s.terminal h done
    have bal := s.balanced i h
    unfold Balanced at bal
    have zz := (s.afterLast h.2.2 done).1
    have e := (s.step _ h.2.1).2
    rw [s.law _ h.2.2, (s.hit _ zz).2] at e
    have e' := (s.step _ h.2.2).2
    rw [(s.hit _ (s.last _ h.2.2 done)).2] at e'
    exact ⟨_, h.2.2, done, .inl ⟨by omega, by omega, de.trans (s.hit _ done).2, e, e'⟩⟩
termination_by s.Sum i

-- Both inputs at positions 1 and 2 have black predecessors.
theorem origins {i y : α} (b : s.col i = B) (g : s.col (s.t i) = G)
    (h : s.C y = s.t i ∨ s.C y = s.t (s.t i)) : s.col y = B := by
  have gy : s.col (s.C y) = G := by
    rcases h with e|e
    · rwa [e]
    · rw [e]; exact (s.start b g).1.2.1
  cases k : s.col y with
  | B => rfl
  | F => rw [s.fixed y k,k] at gy; contradiction
  | G =>
    have gt : s.col (s.t y) = G := by
      have w := s.win y
      cases z : s.col (s.t y) with
      | G => rfl
      | B => rw [s.last _ k z] at gy; contradiction
      | F => simp [tight,k,z] at w
    rw [s.law y gt] at h
    rcases h with e | e
    · have h' := s.inj e
      exact False.elim (s.noGBG gt (h' ▸ b) (by rwa [e]))
    · rw [s.inj (s.inj e),b] at gt
      contradiction

#print axioms balanced
#print axioms noGBG
#print axioms finish
#print axioms origins
end Side
end Tracks
