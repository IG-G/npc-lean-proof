import FiniteSearch

/-! A bounded implementation of the common-transposition proof.
Each recursive call strictly decreases the larger of the two cycle counts. -/
namespace Completion
variable {α : Type} [DecidableEq α]

-- Enumerate until the first return to the start, using a finite bound.
private def trail (f : α → α) (start x : α) : Nat → List α
  | 0 => []
  | k+1 =>
    let y := f x
    x :: (if y = start then [] else trail f start y k)

private theorem trailReach (f : α → α) (start x y : α) (n : Nat)
    (hy : y ∈ trail f start x n) : Reach f x y := by
  induction n generalizing x with
  | zero => simp [trail] at hy
  | succ k ih =>
    rw [trail] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .refl
    · split at hy
      · contradiction
      · exact (Reach.step .refl).trans (ih _ hy)

-- A bounded walk either stays in the recorded segment or returns to
-- the start and admits a shorter description from there.
private theorem trailStep (f : α → α) (start x : α) (n k : Nat) (lt : k < n) :
    it f x k ∈ trail f start x n ∨ ∃ j < k, it f start j = it f x k := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => exact .inl (by simp [it, trail])
    | succ k =>
      rw [it_shift, trail]
      by_cases h : f x = start
      · exact .inr ⟨k, Nat.lt_succ_self k, by rw [h]⟩
      rcases ih (f x) k (by omega) with mem | ⟨j,hj,e⟩
      · exact .inl (List.mem_cons.mpr (.inr (by simpa only [h, ↓reduceIte] using mem)))
      · exact .inr ⟨j, by omega, e⟩

def orbit (l : Lift.Cover α) (f : α → α) (x : α) :=
  trail f x x l.xs.length

theorem orbit_iff (l : Lift.Cover α) (f : α → α) (x y : α) :
    y ∈ orbit l f x ↔ Reach f x y := by
  refine ⟨trailReach f x x y l.xs.length, ?_⟩
  intro p
  obtain ⟨k,hk,rfl⟩ := (reach_bounded l f x y).mp p
  have bounded := List.mem_range.mp hk
  clear hk p
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases trailStep f x x _ k bounded with mem | ⟨j,hj,e⟩
    · exact mem
    · exact e ▸ ih j hj (by omega)

-- For a permutation it suffices to check a single orbit.
def checkOrbit (l : Lift.Cover α) (f : α → α) (hf : Bijective f) (p : α) :
    Decidable (Full f) := by
  let ys := orbit l f p
  letI : Decidable (∀ j, j ∈ ys) := allDec l _ (fun j => inferInstanceAs (Decidable (j ∈ ys)))
  apply decidable_of_iff (∀ j, j ∈ ys)
  constructor
  · intro h i j
    have r (x) := (orbit_iff l f p x).mp (h x)
    exact ((r i).symm l.xs l.all hf.1).trans (r j)
  · exact fun h j => (orbit_iff l f p j).mpr (h p j)

private def meets (l : Lift.Cover α) (f : α → α) (a : α) (xs : List α) :
    Decidable (Hits f a xs) := by
  let ys := orbit l f a
  letI : DecidablePred (Reach f a) := fun y => decidable_of_iff (y ∈ ys) (orbit_iff _ _ _ _)
  unfold Hits
  infer_instance

private def count (l : Lift.Cover α) (f : α → α) : List α → Nat
  | [] => 0
  | i :: is =>
    letI := meets l f i is
    count l f is + if Hits f i is then 0 else 1

private theorem count_eq (l : Lift.Cover α) (f : α → α) (xs : List α) :
    count l f xs = cycles f xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [count,cycles,ih]
    by_cases h : Hits f i is <;> simp [h]

omit [DecidableEq α] in
private theorem atMost (f : α → α) (xs : List α) :
    cycles f xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [cycles,List.length_cons]
    split <;> omega

private def pickPair (l : Lift.Cover α) (P : α → α → Prop)
    (test : ∀ a b, Decidable (P a b)) (ok : ∃ a b, P a b) :
    {p : α × α // P p.1 p.2} := by
  letI (a : α) : DecidablePred (P a) := test a
  letI : DecidablePred (fun a => ∃ b, P a b) := fun a =>
    decidable_of_iff (∃ b ∈ l.xs, P a b)
      ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,l.all b,h⟩⟩
  let a := select l (fun a => ∃ b, P a b) ok
  let b := select l (P a.val) a.property
  exact ⟨(a.val,b.val),b.property⟩

private def join (l : Lift.Cover α) (base : α) (u : α → α) (hu : Bijective u) (fuel : Nat)
    (v : α → α) (hv : Bijective v)
    (parity : cycles v l.xs % 2 = cycles (u ∘ v) l.xs % 2)
    (lt : max (cycles v l.xs) (cycles (u ∘ v) l.xs) < fuel) :
    {w : α → α // Bijective w ∧ Full w ∧ Full (u ∘ w)} := by
  match fuel with
  | 0 => omega
  | fuel + 1 =>
    have h := hu.comp hv
    letI fv := checkOrbit l v hv base
    letI fu := checkOrbit l (u ∘ v) h base
    if both : Full v ∧ Full (u ∘ v) then
      exact ⟨v,hv,both⟩
    else
      let P (a b : α) := a ≠ b ∧ (Full v ∨ ¬ Reach v a b) ∧
        (Full (u ∘ v) ∨ ¬ Reach (u ∘ v) a b)
      let test (a b : α) : Decidable (P a b) := by
        letI := reachDec l v a b
        letI := reachDec l (u ∘ v) a b
        unfold P
        infer_instance
      let p := pickPair l P test (commonPair l.xs l.all hv h both)
      let a := p.val.1
      let b := p.val.2
      have ab : a ≠ b := p.property.1
      have d := descend l.xs l.all hv h both parity ab p.property.2.1
      have e := descend l.xs l.all h hv (fun k => both k.symm) parity.symm ab p.property.2.2
      refine join l base u hu fuel (v ∘ swap a b) (hv.comp (swapBij a b)) ?_ ?_
      · change cycles (v ∘ swap a b) l.xs % 2 = cycles ((u ∘ v) ∘ swap a b) l.xs % 2
        have dv := swapDelta l.xs l.all hv ab
        have duv := swapDelta l.xs l.all h ab
        omega
      · change max (cycles (v ∘ swap a b) l.xs) (cycles ((u ∘ v) ∘ swap a b) l.xs) < fuel
        omega

private def joinEven (l : Lift.Cover α) (base : α) (u : α → α) (hu : Bijective u)
    (even : Even l.xs u) : {v : α → α // Bijective v ∧ Full v ∧ Full (u ∘ v)} :=
  join l base u hu (l.xs.length + 1) id Bijective.id (Eq.symm even)
    (Nat.lt_succ_of_le (by have := atMost id l.xs; have := atMost (u ∘ id) l.xs; omega))

def wireFor (l : Lift.Cover α) (takeperm : α → α) (bij : Bijective takeperm)
    (a b : α) (ne : a ≠ b) :
    {v : α → α // Bijective v ∧ Full v ∧
      (Full (takeperm ∘ v) ∨ Full ((takeperm ∘ swap a b) ∘ v))} := by
  letI : Decidable (Even l.xs takeperm) :=
    decidable_of_iff (count l takeperm l.xs % 2 = count l id l.xs % 2)
      (by simp only [count_eq, Even])
  if even : Even l.xs takeperm then
    let w := joinEven l a takeperm bij even
    exact ⟨w.val,w.property.1,w.property.2.1,.inl w.property.2.2⟩
  else
    have other : Even l.xs (takeperm ∘ swap a b) := by
      have delta := swapDelta l.xs l.all bij ne
      unfold Even at *
      omega
    let w := joinEven l a (takeperm ∘ swap a b) (bij.comp (swapBij a b)) other
    exact ⟨w.val,w.property.1,w.property.2.1,.inr w.property.2.2⟩

#print axioms wireFor
end Completion
