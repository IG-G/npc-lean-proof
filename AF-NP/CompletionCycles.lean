import Completion

/-
Finite permutation lemmas for Section 176 of alternative-reduction.md.
We count orbits by counting the last occurrence of each orbit in a covering
list, which may contain repetitions. This also supplies a termination measure.
The construction here uses common transpositions in place of the cycle-by-cycle
construction in the paper. All existence statements concern arbitrary finite
tables, with finiteness supplied by the list.
-/
namespace Completion

variable {α β γ : Type} {f g : α → α} {x y z a b : α}

theorem Bijective.comp {v : β → γ} {u : α → β} (hv : Bijective v) (hu : Bijective u) :
    Bijective (v ∘ u) :=
  ⟨hv.1.comp hu.1, hv.2.comp hu.2⟩

theorem Bijective.id : Bijective (@id α) := ⟨fun {_ _} h => h, fun x => ⟨x, rfl⟩⟩

-- A finite forward-closed set contains the predecessor of each of its points.
theorem predecessor (xs : List α) (all : ∀ i, i ∈ xs) (inj : Function.Injective f)
    {P : α → Prop} (closed : ∀ i, P i → P (f i)) (hx : P x) :
    ∃ y, P y ∧ f y = x := by
  apply Classical.byContradiction
  intro no
  have grow (n : Nat) : ∃ ys : List α, ys.Nodup ∧ (∀ i ∈ ys, P i) ∧ ys.length = n := by
    induction n with
    | zero => exact ⟨[], .nil, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨ys, distinct, contained, len⟩ := ih
      refine ⟨x :: ys.map f, List.nodup_cons.mpr ⟨?_, ?_⟩, ?_, by simp [len]⟩
      · intro h
        obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
        exact no ⟨y, contained y hy, eq⟩
      · exact List.Pairwise.map f (fun _ _ h e => h (inj e)) distinct
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
          exact closed _ (contained _ hy)
  obtain ⟨ys, h, _, eq⟩ := grow (xs.length + 1)
  have := h.length_le_of_subset (show ys ⊆ xs from fun {i} _ => all i)
  omega

theorem onto (xs : List α) (all : ∀ i, i ∈ xs) (inj : Function.Injective f) :
    Function.Surjective f := by
  intro i
  obtain ⟨j, _, h⟩ := predecessor xs all inj (P := fun _ => True) (fun _ _ => trivial)
    (x := i) trivial
  exact ⟨j, h⟩

theorem Reach.symm (h : Reach f x y) (xs : List α) (all : ∀ i, i ∈ xs)
    (inj : Function.Injective f) : Reach f y x := by
  induction h with
  | refl => exact .refl
  | @step i _ ih =>
    obtain ⟨j, hj, eq⟩ := predecessor xs all inj (P := Reach f (f i))
      (fun _ h => h.step) .refl
    exact (inj eq ▸ hj : Reach f (f i) i).trans ih

-- If a walk ends at an absorbing state, every possible prefix leads to it.
private theorem terminal (h : Reach f x y) (stop : f y = y) (p : Reach f x z) :
    Reach f z y := by
  induction p with
  | refl => exact h
  | step _ ih =>
    have shift {i j : α} (r : Reach f i j) : Reach f (f i) (f j) := by
      induction r with
      | refl => exact .refl
      | step _ ih => exact ih.step
    simpa only [stop] using shift ih

-- Stopping at both cuts detects the first cut after a.
private theorem cut (hab : a ≠ b) (h : Reach f a b)
    (rest : ∀ i, i ≠ a → i ≠ b → g i = f i) :
    Reach g (f a) b := by
  have walk {i} (p : Reach f a i) : i = a ∨ Reach g (f a) i ∨ Reach g (f a) b := by
    induction p with
    | refl => exact Or.inl rfl
    | @step j _ ih =>
      by_cases ja : j = a
      · subst j
        exact Or.inr (Or.inl .refl)
      rcases ih with h | h | h
      · contradiction
      · by_cases jb : j = b
        · subst j
          exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl (rest j ja jb ▸ h.step))
      · exact Or.inr (Or.inr h)
  exact ((walk h).resolve_left (Ne.symm hab)).elim id id

section Swaps

variable [DecidableEq α]

def swap (a b i : α) := if i = a then b else if i = b then a else i

@[simp] theorem swapL (a b : α) : swap a b a = b := by simp [swap]
@[simp] theorem swapR (a b : α) : swap a b b = a := by
  by_cases h : b = a <;> simp [swap, h]

theorem swapOther (ha : x ≠ a) (hb : x ≠ b) : swap a b x = x := by simp [swap, ha, hb]

@[simp] theorem swapSwap (a b x : α) : swap a b (swap a b x) = x := by
  by_cases ha : x = a
  · simp [ha]
  by_cases hb : x = b
  · simp [hb]
  rw [swapOther ha hb, swapOther ha hb]

theorem swapBij (a b : α) : Bijective (swap a b) :=
  ⟨Function.LeftInverse.injective (swapSwap a b), fun i => ⟨_, swapSwap a b i⟩⟩

-- An orbit containing both cuts splits. The two prospective closed walks
-- cannot hit different first cuts after the common point f a.
theorem splitSwap (hab : a ≠ b) (h : Reach f a b) :
    ¬ Reach (f ∘ swap a b) b a := by
  intro p
  let g (i : α) := if i = a ∨ i = b then i else f i
  have ga : g a = a := by simp [g]
  have gb : g b = b := by simp [g]
  have hb := cut (g := g) hab h (by intro i ha hb; simp [g, ha, hb])
  have ha := cut (g := g) (Ne.symm hab) p (by
    intro i hb ha
    simp [g, ha, hb, swapOther ha hb])
  simp only [Function.comp_apply, swapR] at ha
  have q := terminal ha ga hb
  have stay {y} (p : Reach g b y) : y = b := by
    induction p with
    | refl => rfl
    | step _ ih => exact (congrArg g ih).trans gb
  exact hab (stay q)

-- A transposition joining distinct cycles preserves all old reachability.
structure Join (f g : α → α) (a b : α) : Prop where
  separate : ¬ Reach f a b
  keep : ∀ {i j}, Reach f i j → Reach g i j
  link : Reach g a b
  back : ∀ {i j}, Reach g i j →
    Reach f i j ∨ (Reach f a i ∨ Reach f b i) ∧ (Reach f a j ∨ Reach f b j)

theorem joinSwap (xs : List α) (all : ∀ i, i ∈ xs) (hf : Bijective f)
    (h : ¬ Reach f a b) : Join f (f ∘ swap a b) a b := by
  let g := f ∘ swap a b
  have hg : Bijective g := hf.comp (swapBij a b)
  have ga : g a = f b := by simp [g]
  have gb : g b = f a := by simp [g]
  have link : Reach g a b := by
    have walk {y} (p : Reach f (f b) y) : Reach g a y := by
      induction p with
      | refl => exact ga ▸ Reach.step (f := g) (Reach.refl (x := a))
      | @step i old ih =>
        by_cases ib : i = b
        · exact ib ▸ ga ▸ Reach.step (f := g) (Reach.refl (x := a))
        have ia : i ≠ a := by
          intro e
          subst i
          exact h ((Reach.step Reach.refl |>.trans old).symm xs all hf.1)
        have eq : g i = f i := congrArg f (swapOther ia ib)
        exact eq ▸ ih.step
    exact walk ((Reach.step Reach.refl).symm xs all hf.1)
  refine ⟨h, ?_, link, ?_⟩
  · intro i j p
    induction p with
    | refl => exact .refl
    | @step k _ ih =>
      apply ih.trans
      by_cases ka : k = a
      · subst k
        exact gb ▸ link.step
      by_cases kb : k = b
      · subst k
        exact ga ▸ (link.symm xs all hg.1).step
      have eq : g k = f k := congrArg f (swapOther ka kb)
      exact eq ▸ Reach.step (f := g) (Reach.refl (x := k))
  · intro i j p
    induction p with
    | refl => exact Or.inl .refl
    | @step k _ ih =>
      by_cases ka : k = a
      · subst k
        refine Or.inr ⟨?_, Or.inr (by rw [Function.comp_apply, swapL]; exact .step .refl)⟩
        exact ih.elim (fun h => Or.inl (h.symm xs all hf.1)) (fun h => h.1)
      by_cases kb : k = b
      · subst k
        refine Or.inr ⟨?_, Or.inl (by rw [Function.comp_apply, swapR]; exact .step .refl)⟩
        exact ih.elim (fun h => Or.inr (h.symm xs all hf.1)) (fun h => h.1)
      rw [Function.comp_apply, swapOther ka kb]
      exact ih.imp Reach.step (fun h => ⟨h.1, h.2.imp Reach.step Reach.step⟩)

end Swaps

section Counting

open scoped Classical

def Hits (f : α → α) (a : α) (xs : List α) := ∃ i ∈ xs, Reach f a i

theorem hits_cons {xs : List α} : Hits f a (x :: xs) ↔ Reach f a x ∨ Hits f a xs := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨x, List.mem_cons.mpr (.inl rfl), h⟩
    · exact ⟨i, List.mem_cons.mpr (.inr hi), h⟩

noncomputable def cycles (f : α → α) : List α → Nat
  | [] => 0
  | i :: is => if Hits f i is then cycles f is else cycles f is + 1

private theorem hits_congr (xs : List α) (all : ∀ i, i ∈ xs)
    (hf : Bijective f) (h : Reach f a b) (ys : List α) :
    Hits f a ys ↔ Hits f b ys := by
  constructor
  · rintro ⟨i, hi, p⟩
    exact ⟨i, hi, (h.symm xs all hf.1).trans p⟩
  · rintro ⟨i, hi, p⟩
    exact ⟨i, hi, h.trans p⟩

-- The two old classes meet the list precisely when both old contributions
-- were counted. The merged class then contributes only once.
private theorem joinDelta (xs : List α) (all : ∀ i, i ∈ xs)
    (hf : Bijective f) (hg : Bijective g) (j : Join f g a b) (ys : List α) :
    cycles f ys = cycles g ys + if Hits f a ys ∧ Hits f b ys then 1 else 0 := by
  induction ys with
  | nil => simp [cycles, Hits]
  | cons i ys ih =>
    have meet : Hits g a ys ↔ Hits f a ys ∨ Hits f b ys := by
      constructor
      · rintro ⟨x, hx, h⟩
        rcases j.back h with p | ⟨_, p | p⟩
        · exact Or.inl ⟨x, hx, p⟩
        · exact Or.inl ⟨x, hx, p⟩
        · exact Or.inr ⟨x, hx, p⟩
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · exact ⟨x, hx, j.keep h⟩
        · exact ⟨x, hx, j.link.trans (j.keep h)⟩
    rw [cycles, cycles, ih, hits_cons, hits_cons]
    by_cases ha : Reach f a i
    · have hb : ¬ Reach f b i := fun h =>
        j.separate (ha.trans (h.symm xs all hf.1))
      rw [← hits_congr xs all hf ha ys, ← hits_congr xs all hg (j.keep ha) ys, meet]
      by_cases h : Hits f a ys <;> by_cases k : Hits f b ys <;> simp [ha, hb, h, k]
    by_cases hb : Reach f b i
    · rw [← hits_congr xs all hf hb ys,
        ← hits_congr xs all hg (j.link.trans (j.keep hb)) ys, meet]
      by_cases h : Hits f a ys <;> by_cases k : Hits f b ys <;> simp [ha, hb, h, k]
    have same : Hits g i ys ↔ Hits f i ys := by
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, (j.back h).resolve_right (fun k => k.1.elim ha hb)⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, j.keep h⟩
    rw [same]
    by_cases h : Hits f i ys <;> simp [h, ha, hb] <;> omega

theorem Join.count (j : Join f g a b) (xs : List α) (all : ∀ i, i ∈ xs)
    (hf : Bijective f) (hg : Bijective g) :
    cycles f xs = cycles g xs + 1 := by
  rw [joinDelta xs all hf hg j, ite_eq_left]
  exact ⟨⟨a, all a, .refl⟩, ⟨b, all b, .refl⟩⟩

theorem cycles_pos (f : α → α) (ys : List α) (ne : ys ≠ []) : 0 < cycles f ys := by
  induction ys with
  | nil => contradiction
  | cons i is ih =>
    by_cases h : is = []
    · simp [h, cycles, Hits]
    rw [cycles]
    split <;> have := ih h <;> omega

theorem cycles_full (h : Full f) (ys : List α) (ne : ys ≠ []) : cycles f ys = 1 := by
  induction ys with
  | nil => contradiction
  | cons i is ih =>
    cases is with
    | nil => simp [cycles, Hits]
    | cons j js =>
      rw [cycles, ite_eq_left]
      · exact ih (by simp)
      · exact ⟨j, by simp, h _ _⟩

theorem notFull {f : α → α} (h : ¬ Full f) : ∃ a b, ¬ Reach f a b := by
  exact Classical.byContradiction fun no =>
    h fun a b => Classical.byContradiction fun k => no ⟨a, b, k⟩

theorem one_full (xs : List α) (all : ∀ i, i ∈ xs) (hf : Bijective f)
    (one : cycles f xs = 1) : Full f := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨a, b, h⟩ := notFull no
  have ne : xs ≠ [] := fun e => by have := all a; simp [e] at this
  have c := (joinSwap xs all hf h).count xs all hf (hf.comp (swapBij a b))
  have p := cycles_pos (f ∘ swap a b) xs ne
  omega

variable [DecidableEq α]

theorem swapDelta (xs : List α) (all : ∀ i, i ∈ xs) (hf : Bijective f) (hab : a ≠ b) :
    cycles f xs = cycles (f ∘ swap a b) xs + 1 ∨
    cycles (f ∘ swap a b) xs = cycles f xs + 1 := by
  have hg := hf.comp (swapBij a b)
  by_cases h : Reach f a b
  · have no : ¬ Reach (f ∘ swap a b) a b :=
      fun p => splitSwap hab h (p.symm xs all hg.1)
    have j := joinSwap xs all hg no
    have e : (f ∘ swap a b) ∘ swap a b = f := by funext i; simp
    rw [e] at j
    exact Or.inr (j.count xs all hg hf)
  exact Or.inl ((joinSwap xs all hf h).count xs all hf hg)

end Counting


section Factor

-- Given two disconnected permutations, some pair separates both. A connected
-- permutation imposes no restriction on the pair.
private theorem pair (xs : List α) (all : ∀ i, i ∈ xs)
    (hf : Bijective f) (hg : Bijective g) (nf : ¬ Full f) :
    ∃ a b, ¬ Reach f a b ∧ (Full g ∨ ¬ Reach g a b) := by
  obtain ⟨a, b, ab⟩ := notFull nf
  by_cases ng : Full g
  · exact ⟨a, b, ab, .inl ng⟩
  by_cases gab : Reach g a b
  · have other : ∃ c, ¬ Reach g a c := by
      apply Classical.byContradiction
      intro no
      have every (i) : Reach g a i := Classical.byContradiction fun h => no ⟨i, h⟩
      exact ng (fun i j => ((every i).symm xs all hg.1).trans (every j))
    obtain ⟨c, ac⟩ := other
    by_cases fac : Reach f a c
    · exact ⟨b, c, fun h => ab (fac.trans (h.symm xs all hf.1)),
        .inr (fun h => ac (gab.trans h))⟩
    exact ⟨a, c, fac, .inr ac⟩
  exact ⟨a, b, ab, .inr gab⟩

theorem commonPair (xs : List α) (all : ∀ i, i ∈ xs)
    (hf : Bijective f) (hg : Bijective g) (no : ¬ (Full f ∧ Full g)) :
    ∃ a b, a ≠ b ∧ (Full f ∨ ¬ Reach f a b) ∧ (Full g ∨ ¬ Reach g a b) := by
  by_cases k : Full f
  · obtain ⟨a, b, p, q⟩ := pair xs all hg hf (fun h => no ⟨k, h⟩)
    exact ⟨a, b, fun h => p (h ▸ .refl), q, .inr p⟩
  obtain ⟨a, b, p, q⟩ := pair xs all hf hg k
  exact ⟨a, b, fun h => p (h ▸ .refl), .inr p, q⟩

-- A common swap decreases the greater cycle count. If one permutation
-- is full, parity forces the other to have at least three cycles.
theorem descend [DecidableEq α] (xs : List α) (all : ∀ i, i ∈ xs)
    (hf : Bijective f) (hg : Bijective g) (no : ¬ (Full f ∧ Full g))
    (parity : cycles f xs % 2 = cycles g xs % 2) (hab : a ≠ b)
    (p : Full f ∨ ¬ Reach f a b) :
    cycles (f ∘ swap a b) xs < max (cycles f xs) (cycles g xs) := by
  rcases p with p | p
  · have ne : xs ≠ [] := fun e => by have := all a; simp [e] at this
    have one := cycles_full p xs ne
    have many : cycles g xs ≠ 1 := fun h => no ⟨p, one_full xs all hg h⟩
    have delta := swapDelta xs all hf hab
    omega
  · have delta := (joinSwap xs all hf p).count xs all hf (hf.comp (swapBij a b))
    omega

theorem simultaneous (xs : List α) (all : ∀ i, i ∈ xs) {u v : α → α}
    (hu : Bijective u) (hv : Bijective v)
    (parity : cycles v xs % 2 = cycles (u ∘ v) xs % 2) :
    ∃ w, Bijective w ∧ Full w ∧ Full (u ∘ w) := by
  classical
  generalize eq : max (cycles v xs) (cycles (u ∘ v) xs) = n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    have h := hu.comp hv
    by_cases both : Full v ∧ Full (u ∘ v)
    · exact ⟨v, hv, both⟩
    obtain ⟨a, b, ab, p, q⟩ := commonPair xs all hv h both
    have d := descend xs all hv h both parity ab p
    have e := descend xs all h hv (fun k => both k.symm) parity.symm ab q
    refine ih (max (cycles (v ∘ swap a b) xs) (cycles ((u ∘ v) ∘ swap a b) xs))
      (by omega) (hv.comp (swapBij a b)) ?_ rfl
    change cycles (v ∘ swap a b) xs % 2 = cycles ((u ∘ v) ∘ swap a b) xs % 2
    have dv := swapDelta xs all hv ab
    have duv := swapDelta xs all h ab
    omega

-- Evenness is the usual cycle-count test, with the size of the underlying
-- type counted by the orbits of the identity.
def Even (xs : List α) (u : α → α) := cycles u xs % 2 = cycles id xs % 2

theorem factor_even (xs : List α) (all : ∀ i, i ∈ xs) {u : α → α}
    (hu : Bijective u) (even : Even xs u) :
    ∃ v, Bijective v ∧ Full v ∧ Full (u ∘ v) :=
  simultaneous xs all hu Bijective.id (Eq.symm even)

theorem factor_spare [DecidableEq α] (xs : List α) (all : ∀ i, i ∈ xs) {u : α → α}
    (hu : Bijective u) (ab : a ≠ b) :
    ∃ v, Bijective v ∧ Full v ∧ (Full (u ∘ v) ∨ Full ((u ∘ swap a b) ∘ v)) := by
  by_cases even : Even xs u
  · obtain ⟨v, hv, p, q⟩ := factor_even xs all hu even
    exact ⟨v, hv, p, .inl q⟩
  have other : Even xs (u ∘ swap a b) := by
    have delta := swapDelta xs all hu ab
    unfold Even at *
    omega
  obtain ⟨v, hv, p, q⟩ := factor_even xs all (hu.comp (swapBij a b)) other
  exact ⟨v, hv, p, .inr q⟩

#print axioms factor_even
#print axioms factor_spare

end Factor

end Completion
