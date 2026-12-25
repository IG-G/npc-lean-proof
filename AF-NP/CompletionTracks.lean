import CompletionCycles

/-
Simultaneous completion of the contracted tables in Sections 175-176 of
alternative-reduction.md. A label i denotes an end in P. We index starts in
F by their H-path end r(i), so the H return map is the wire itself and
the input path table already incorporates the change of coordinates r⁻¹.
The two phases of each path remain separate, even for parallel edges.

Theorem complete chooses a wire and the two/three-point string lengths.
Its hypotheses concern only the path table, the two spare labels, and a
finite enumeration. No matching or cycle assumption is made.
-/
namespace Completion

variable {α β : Type}

theorem twoCover (xs : List α) (all : ∀ i, i ∈ xs) :
    ∀ t : α × Bool, t ∈ xs.map (fun x => (x, false)) ++ xs.map (fun x => (x, true)) := by
  rintro ⟨i, b⟩
  cases b <;> simp [all]

theorem Bijective.inverse {f : α → β} (hf : Bijective f) :
    ∃ g : β → α, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  exact ⟨fun y => Classical.choose (hf.2 y), fun i => hf.1 (Classical.choose_spec (hf.2 (f i))),
    fun j => Classical.choose_spec (hf.2 j)⟩

structure Pairing (s : α → α) : Prop where
  inv : ∀ x, s (s x) = x
  free : ∀ x, s x ≠ x

section Matching

variable {s t : α → α}

private def walk (r : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => r (walk r x n)

private theorem walkNext {r : α → α} (x : α) (n : Nat) :
    walk r x (n+1) = walk r (r x) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg r ih

-- Following the alternating product never takes a point to its mate.
-- At each step a putative coincidence would be one of the two shorter
-- coincidences, possibly with the starting point shifted by one step.
private theorem separate (hs : Pairing s) (ht : Pairing t) (x : α) :
    ¬ Reach (s ∘ t) x (s x) := by
  let r := s ∘ t
  have avoid (n : Nat) (i : α) : walk r i n ≠ s i ∧ walk r i n ≠ t i := by
    induction n generalizing i with
    | zero => exact ⟨Ne.symm (hs.free i), Ne.symm (ht.free i)⟩
    | succ n ih =>
      constructor
      · intro e
        have h := congrArg (t ∘ s) e
        simp only [walk, r, Function.comp_apply, hs.inv, ht.inv] at h
        exact (ih i).2 h
      · rw [walkNext]
        have e : s (r i) = t i := hs.inv _
        exact e ▸ (ih (r i)).1
  have steps {y} (p : Reach r x y) : ∃ n, walk r x n = y := by
    induction p with
    | refl => exact ⟨0, rfl⟩
    | step _ ih =>
      obtain ⟨n, e⟩ := ih
      exact ⟨n+1, congrArg r e⟩
  intro h
  obtain ⟨n, e⟩ := steps h
  exact (avoid n x).1 e

-- Orient each component by choosing one of the two product orbits.
def cell (s t : α → α) (i j : α) := Reach (s ∘ t) i j ∨ Reach (s ∘ t) (s i) j

theorem orientation (xs : List α) (all : ∀ i, i ∈ xs) (hs : Pairing s) (ht : Pairing t)
    (rep : α → α) (mem : ∀ i, cell s t i (rep i))
    (congr : ∀ {i j}, cell s t i = cell s t j → rep i = rep j) :
    let c (i : α) := Reach (s ∘ t) i (rep i)
    (∀ i, c (s i) ↔ ¬ c i) ∧ (∀ i, c (t i) ↔ ¬ c i) := by
  let r := s ∘ t
  have inj : Function.Injective r :=
    (Function.LeftInverse.injective hs.inv).comp (Function.LeftInverse.injective ht.inv)
  have shift (i j : α) : Reach r (r i) j ↔ Reach r i j :=
    ⟨fun h => (Reach.step .refl).trans h,
      fun h => ((Reach.step .refl).symm xs all inj).trans h⟩
  let c (i : α) := Reach r i (rep i)
  have flip (i : α) : c (s i) ↔ ¬ c i := by
    have eq : rep (s i) = rep i := congr (by funext j; simp [cell, hs.inv, or_comm])
    unfold c
    rw [eq]
    constructor
    · intro p q
      exact separate hs ht i (q.trans (p.symm xs all inj))
    · intro n
      exact (mem i).resolve_left n
  refine ⟨flip, fun i => ?_⟩
  have eq : rep (t i) = rep (s i) := by
    apply congr
    funext j
    have h : r (t i) = s i := congrArg s (ht.inv i)
    unfold cell
    rw [← shift (t i) j, h, hs.inv]
    exact propext (or_congr_right (shift i j))
  change c (t i) ↔ ¬ c i
  rw [← flip]
  unfold c
  rw [eq, ← shift (t i), show r (t i) = s i from congrArg s (ht.inv i)]

def flip (t : α × Bool) := (t.1, !t.2)

theorem flipPair : Pairing (@flip α) where
  inv := by intro x; simp [flip]
  free := by rintro ⟨i, b⟩; cases b <;> simp [flip]

def first (path : α × Bool → α × Bool) (take : α → Bool) (i : α) :=
  (path (i, take i)).1

-- The two involutions exchange the starts at one index and the ends
-- at one index. Opposite colours at both ends give a perfect matching.
theorem endPair {path inv : α × Bool → α × Bool}
    (left : ∀ i, inv (path i) = i) (right : ∀ i, path (inv i) = i) :
    Pairing (fun i => inv (flip (path i))) := by
  let t (i : α × Bool) := inv (flip (path i))
  have ht : Pairing t := by
    constructor
    · intro i
      unfold t
      rw [right, flipPair.inv, left]
    · intro i h
      have e := congrArg path h
      unfold t at e
      rw [right] at e
      exact flipPair.free _ e
  exact ht

def chooseMatching (xs : List α) (all : ∀ i, i ∈ xs) {path inv : α × Bool → α × Bool}
    (bij : Bijective path) (left : ∀ i, inv (path i) = i)
    (c : α × Bool → Prop) [DecidablePred c]
    (sFlip : ∀ i, c (flip i) ↔ ¬ c i) (tFlip : ∀ i, c (inv (flip (path i))) ↔ ¬ c i) :
    {take : α → Bool // Bijective (first path take)} := by
  let take (i : α) := if c (i, false) then false else true
  have chosen (i : α) : c (i, take i) := by
    unfold take
    split
    · assumption
    · exact (sFlip (i, false)).mpr (by assumption)
  have inj : Function.Injective (first path take) := by
    intro i j h
    change (path (i, take i)).1 = (path (j, take j)).1 at h
    have pair {x y : α × Bool} (e : x.1 = y.1) : x = y ∨ flip x = y := by
      rcases x with ⟨a, k⟩
      rcases y with ⟨b, l⟩
      change a = b at e
      subst b
      cases k <;> cases l <;> simp [flip]
    rcases pair h with eq | eq
    · exact congrArg Prod.fst (bij.1 eq)
    · have e : inv (flip (path (i, take i))) = (j, take j) := by rw [eq, left]
      exact False.elim ((tFlip _ |>.mp (e.symm ▸ chosen j)) (chosen i))
  exact ⟨take, inj, onto xs all inj⟩

theorem matching (xs : List α) (all : ∀ i, i ∈ xs) {path : α × Bool → α × Bool}
    (bij : Bijective path) : ∃ take : α → Bool, Bijective (first path take) := by
  classical
  obtain ⟨inv, left, right⟩ := bij.inverse
  let t (i : α × Bool) := inv (flip (path i))
  have existsAt (i : α × Bool) : ∃ j, cell flip t i j := ⟨i, .inl .refl⟩
  let rep (i : α × Bool) := Classical.choose (existsAt i)
  have congr {i j : α × Bool} (h : cell flip t i = cell flip t j) : rep i = rep j := by
    have same : ∀ (P Q : α × Bool → Prop) (a : ∃ z, P z) (b : ∃ z, Q z),
        P = Q → Classical.choose a = Classical.choose b := by
      intro P Q a b e
      subst Q
      rfl
    exact same _ _ (existsAt i) (existsAt j) h
  have h := orientation _ (twoCover xs all) flipPair (endPair left right) rep
    (fun i => Classical.choose_spec (existsAt i)) congr
  obtain ⟨take, ht⟩ := chooseMatching xs all bij left
    (fun i => Reach (flip ∘ t) i (rep i)) h.1 h.2
  exact ⟨take, ht⟩

end Matching

section Spare

variable [DecidableEq α] {path : α × Bool → α × Bool} {p q : α}

-- On the two spare indices the matching is either identity or exchange.
-- Complement both choices. Elsewhere the same paths remain selected.
def toggle (hpq : p ≠ q)
    (h1 : path (p, false) = (q, false)) (h2 : path (q, false) = (p, false))
    (h3 : path (p, true) = (p, true)) (h4 : path (q, true) = (q, true))
    {take : α → Bool} (h : Bijective (first path take)) :
    {other // first path other = first path take ∘ swap p q} := by
  let other (i : α) := if i = p ∨ i = q then !take i else take i
  have diff : first path take p ≠ first path take q := fun e => hpq (h.1 e)
  have eq : take p = take q := by
    unfold first at diff
    cases a : take p <;> cases b : take q <;> simp_all only [ne_eq, not_true_eq_false]
  refine ⟨other, ?_⟩
  funext i
  by_cases ip : i = p
  · subst i
    cases e : take q <;> simp [first, other, eq, e, h1, h2, h3, h4]
  by_cases iq : i = q
  · subst i
    cases e : take q <;> simp [first, other, eq, e, h1, h2, h3, h4]
  simp [first, other, ip, iq, swapOther ip iq]

theorem wireMatching (xs : List α) (all : ∀ i, i ∈ xs) (bij : Bijective path) (hpq : p ≠ q)
    (h1 : path (p, false) = (q, false)) (h2 : path (q, false) = (p, false))
    (h3 : path (p, true) = (p, true)) (h4 : path (q, true) = (q, true)) :
    ∃ (wire : α → α) (take : α → Bool), Bijective wire ∧ Full wire ∧
      Bijective (first path take) ∧ Full (first path take ∘ wire) := by
  obtain ⟨take, ht⟩ := matching xs all bij
  obtain ⟨wire, hw, fw, f | f⟩ := factor_spare xs all ht hpq
  · exact ⟨wire, take, hw, fw, ht, f⟩
  · obtain ⟨other, eq⟩ := toggle hpq h1 h2 h3 h4 ht
    exact ⟨wire, other, hw, fw, by rw [eq]; exact ht.comp (swapBij _ _), by rwa [eq]⟩

end Spare

def run (path : α × Bool → α × Bool) (wire : α → α) (short : α → Bool)
    (t : α × Bool) := path (wire t.1, short t.1 ^^ t.2)

section Tracks

variable {path : α × Bool → α × Bool} {wire : α → α}

theorem runBij (hp : Bijective path) (hw : Bijective wire) (short : α → Bool) :
    Bijective (run path wire short) := by
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    obtain ⟨e, d⟩ := Prod.mk.inj (hp.1 h)
    change wire i = wire j at e
    have := hw.1 e
    subst j
    exact congrArg (Prod.mk i) (Bool.xor_right_inj.mp d)
  · intro t
    obtain ⟨⟨j, b⟩, h⟩ := hp.2 t
    obtain ⟨i, rfl⟩ := hw.2 j
    exact ⟨(i, short i ^^ b), by simpa [run] using h⟩

def Unified (f : α × Bool → α × Bool) (rep : α → Bool) :=
  ∀ i j, Reach f (i, rep i) (j, rep j)

-- The first set of strings keeps the chosen paths in one orbit.
private def initial {take : α → Bool} {back : α → α}
    (left : ∀ i, back (first path take i) = i) (h : Full (first path take ∘ wire)) :
    {a : (α → Bool) × (α → Bool) // Unified (run path wire a.2) a.1} := by
  let rep (i : α) := (path (back i, take (back i))).2
  have target (i : α) : path (i, take i) = (first path take i, rep (first path take i)) := by
    unfold rep
    rw [left]
    rfl
  let short (i : α) := take (wire i) ^^ rep i
  have next (i : α) : run path wire short (i, rep i) =
      ((first path take ∘ wire) i, rep ((first path take ∘ wire) i)) := by
    simpa [run, short] using target (wire i)
  refine ⟨(rep, short), fun i j => ?_⟩
  have r := h i j
  induction r with
  | refl => exact .refl
  | @step k _ ih => exact next k ▸ ih.step

-- Changing from two new points to three, or conversely, exchanges exactly
-- the two outgoing successors at one end. No other end is changed.
theorem flipString [DecidableEq α] (path : α × Bool → α × Bool) (wire : α → α)
    (short : α → Bool) (i : α) :
    run path wire (fun j => if j = i then !short i else short j) =
      run path wire short ∘ swap (i, false) (i, true) := by
  funext t
  rcases t with ⟨j, b⟩
  by_cases e : j = i
  · subst j
    cases b <;> cases h : short i <;> simp [run, h]
  · simp [run, swap, e]

-- Scan the ends once. A change is made only when its two tracks currently
-- lie in different orbits, so all connections already made survive.
private def connect [DecidableEq α] (xs : List α) (all : ∀ i, i ∈ xs)
    (test : ∀ (f : α × Bool → α × Bool) (x y : α × Bool), Decidable (Reach f x y))
    (hp : Bijective path) (hw : Bijective wire) {rep short : α → Bool}
    (unified : Unified (run path wire short) rep) :
    (ys : List α) → {choice // Unified (run path wire choice) rep ∧
      ∀ i ∈ ys, Reach (run path wire choice) (i, false) (i, true)}
  | [] => ⟨short, unified, by simp⟩
  | i :: ys => by
    obtain ⟨old, u, done⟩ := connect xs all test hp hw unified ys
    letI := test (run path wire old) (i, false) (i, true)
    by_cases h : Reach (run path wire old) (i, false) (i, true)
    · refine ⟨old, u, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h
      · exact done j hj
    have j := joinSwap _ (twoCover xs all) (runBij hp hw old) h
    refine ⟨fun k => if k = i then !old i else old k, ?_, ?_⟩
    · rw [flipString]
      exact fun a b => j.keep (u a b)
    · rw [flipString]
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact j.link
      · exact j.keep (done k hk)

def joinWith [DecidableEq α] (xs : List α) (all : ∀ i, i ∈ xs)
    (test : ∀ (f : α × Bool → α × Bool) (x y : α × Bool), Decidable (Reach f x y))
    (hp : Bijective path) (hw : Bijective wire) {take : α → Bool} {back : α → α}
    (left : ∀ i, back (first path take i) = i) (h : Full (first path take ∘ wire)) :
    {short // Full (run path wire short)} := by
  obtain ⟨⟨rep, old⟩, u⟩ := initial left h
  obtain ⟨short, connected, joined⟩ := connect xs all test hp hw u xs
  have within (i : α) (b c : Bool) : Reach (run path wire short) (i, b) (i, c) := by
    cases b <;> cases c
    · exact .refl
    · exact joined i (all i)
    · exact (joined i (all i)).symm _ (twoCover xs all) (runBij hp hw short).1
    · exact .refl
  refine ⟨short, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩
  exact (within i b _).trans ((connected i j).trans (within j _ c))

theorem joinTracks [DecidableEq α] (xs : List α) (all : ∀ i, i ∈ xs)
    (hp : Bijective path) (hw : Bijective wire) {take : α → Bool}
    (ht : Bijective (first path take)) (h : Full (first path take ∘ wire)) :
    ∃ short, Full (run path wire short) := by
  classical
  obtain ⟨back, left, _⟩ := ht.inverse
  obtain ⟨short, full⟩ := joinWith xs all (fun _ _ _ => inferInstance) hp hw left h
  exact ⟨short, full⟩

end Tracks

-- false means three singletons (four arrows preserve phase), true means
-- two singletons (three arrows exchange phase).
theorem complete (P : Type) [DecidableEq P] (xs : List P) (cover : ∀ i, i ∈ xs)
    (path : P × Bool → P × Bool) (bij : Bijective path)
    (p q : P) (hpq : p ≠ q)
    (h1 : path (p, false) = (q, false)) (h2 : path (q, false) = (p, false))
    (h3 : path (p, true) = (p, true)) (h4 : path (q, true) = (q, true)) :
    ∃ (wire : P → P) (short : P → Bool), Bijective wire ∧ Full wire ∧
      Full (fun t : P × Bool => path (wire t.1, Bool.xor (short t.1) t.2)) := by
  obtain ⟨wire, take, hw, fw, ht, h⟩ := wireMatching xs cover bij hpq h1 h2 h3 h4
  obtain ⟨short, full⟩ := joinTracks xs cover bij hw ht h
  exact ⟨wire, short, hw, fw, full⟩

#print axioms matching
#print axioms joinTracks
#print axioms complete

end Completion
