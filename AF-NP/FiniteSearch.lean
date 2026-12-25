import CompletionCycles
import Sides

/-! Bounded searches used to make the public choices executable.
All ordering decisions refer to a supplied enumeration of the type. -/
namespace Completion

variable {α β : Type}

def it (f : α → α) (x : α) : Nat → α
  | 0 => x
  | k+1 => f (it f x k)

theorem itReach (f : α → α) (x : α) (n : Nat) : Reach f x (it f x n) := by
  induction n with
  | zero => exact .refl
  | succ k ih => exact ih.step

private theorem traced {f : α → α} {x y : α} (e : Reach f x y) :
    ∃ ys : List α, ys.Nodup ∧ y ∈ ys ∧ ∀ z ∈ ys, ∃ k < ys.length, it f x k = z := by
  classical
  induction e with
  | refl =>
    refine ⟨[x],by simp,by simp,?_⟩
    intro z h
    exact ⟨0,by simp,by simpa [it] using (List.mem_singleton.mp h).symm⟩
  | @step y _ ih =>
    obtain ⟨xs,nd,hy,seen⟩ := ih
    by_cases h : f y ∈ xs
    · exact ⟨xs,nd,h,seen⟩
    refine ⟨f y :: xs,List.nodup_cons.mpr ⟨h,nd⟩,by simp,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · obtain ⟨k,hk,hk'⟩ := seen y hy
      exact ⟨k+1,Nat.succ_lt_succ hk,by rw [it,hk']⟩
    · obtain ⟨k,hk,hk'⟩ := seen z hz
      exact ⟨k,Nat.lt_succ_of_lt hk,hk'⟩

theorem reach_bounded (l : Lift.Cover α) (f : α → α) (x y : α) :
    Reach f x y ↔ ∃ k ∈ List.range l.xs.length, it f x k = y := by
  constructor
  · intro h
    obtain ⟨ys,nd,hy,seen⟩ := traced h
    have le := nd.length_le_of_subset (show ys ⊆ l.xs from fun z _ => l.all z)
    obtain ⟨k,hk,hk'⟩ := seen y hy
    exact ⟨k,List.mem_range.mpr (Nat.lt_of_lt_of_le hk le),hk'⟩
  · rintro ⟨k,_,rfl⟩; exact itReach _ _ _

-- Return the lookup inside a subtype so the map is evaluated once,
-- before any point queries. The wrapper expands at the call site.
@[noinline] private def cached [DecidableEq α] (l : Lift.Cover α) (f : α → β) :
    {g : α → β // g = f} := by
  let values := l.xs.map f
  refine ⟨fun i => values[l.xs.idxOf i]'(by
    simp only [values,List.length_map]
    exact List.idxOf_lt_length_iff.mpr (l.all i)),?_⟩
  funext i
  simp [values,List.getElem_idxOf]

@[macro_inline] def tabulate [DecidableEq α] (l : Lift.Cover α) (f : α → β) : α → β :=
  (cached l f).val

theorem tabulate_eq [DecidableEq α] (l : Lift.Cover α) (f : α → β) : tabulate l f = f :=
  (cached l f).property

theorem it_shift (f : α → α) (x : α) (k : Nat) :
    it f x (k+1) = it f (f x) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

/-- Test the first n points of one forward walk. At most n comparisons
and n applications of f are needed, even if the destination is absent. -/
def hit [DecidableEq α] (f : α → α) (y : α) (x : α) (n : Nat) : Bool :=
  match n with
  | 0 => false
  | k+1 => decide (x = y) || hit f y (f x) k

theorem hit_iff [DecidableEq α] (f : α → α) (y x : α) (n : Nat) :
    hit f y x n = true ↔ ∃ k ∈ List.range n, it f x k = y := by
  induction n generalizing x with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp only [List.mem_range]
    constructor
    · rintro (eq | ⟨k,lt,eq⟩)
      · exact ⟨0,Nat.succ_pos _,eq⟩
      · exact ⟨k+1,Nat.succ_lt_succ lt,(it_shift _ _ _).trans eq⟩
    · rintro ⟨k,lt,eq⟩
      cases k with
      | zero => exact Or.inl eq
      | succ k => exact Or.inr ⟨k,Nat.lt_of_succ_lt_succ lt,(it_shift _ _ _).symm.trans eq⟩

def reachDec [DecidableEq α] (l : Lift.Cover α) (f : α → α) (x y : α) :
    Decidable (Reach f x y) :=
  decidable_of_iff (hit f y x l.xs.length = true)
    ((hit_iff f y x _).trans (reach_bounded l f x y).symm)

def allDec (l : Lift.Cover α) (P : α → Prop) (d : ∀ i, Decidable (P i)) :
    Decidable (∀ x, P x) := by
  letI : DecidablePred P := d
  exact decidable_of_iff (∀ x ∈ l.xs, P x)
    ⟨fun h x => h x (l.all x),fun h x _ => h x⟩

def select (l : Lift.Cover α) (P : α → Prop) [DecidablePred P] (h : ∃ i, P i) :
    {i : α // P i} := by
  let result := l.xs.find? (fun x => decide (P x))
  have ok : result.isSome := by
    obtain ⟨i,hi⟩ := h
    exact List.find?_isSome.mpr ⟨i,l.all i,decide_eq_true hi⟩
  exact ⟨result.get ok,of_decide_eq_true (List.find?_some (p := fun x => decide (P x)) (l := l.xs) (Option.some_get ok).symm)⟩

def inverseOf [DecidableEq α] (l : Lift.Cover α) (f : α → α) (bij : Bijective f) :
    {g : α → α // (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)} := by
  let v (y : α) := select l (fun x => f x = y) (bij.2 y)
  refine ⟨fun i => (v i).val,fun x => bij.1 (v (f x)).property,fun y => (v y).property⟩

#print axioms reach_bounded
#print axioms hit_iff
#print axioms reachDec
#print axioms tabulate_eq
#print axioms inverseOf
end Completion
