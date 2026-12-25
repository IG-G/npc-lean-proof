import CompletionRotation
import FiniteSearch

/-!
A finite choice of cyclic order in Section 173. Start with singleton
cycles and scan ordered pairs of occurrences once. Each exchange joins
two cycles at the same vertex. The join lemma ensures that every pair
connected earlier stays connected through all subsequent exchanges.
-/
namespace GraphSlots
open Completion
variable {E V α : Type}

namespace RotationScan

structure State (v : α → V) where
  f : α → α
  bij : Bijective f
  same : ∀ i, v (f i) = v i

variable [DecidableEq α] [DecidableEq V] {v : α → V}

def exchange (s : State v) (i j : α) (h : v i = v j) : State v where
  f := s.f ∘ swap i j
  bij := s.bij.comp (swapBij i j)
  same k := by
    rw [Function.comp_apply, s.same]
    by_cases ki : k = i
    · simpa [ki] using h.symm
    by_cases kj : k = j
    · simpa [kj] using h
    rw [swapOther ki kj]

variable (test : ∀ (f : α → α) i j, Decidable (Reach f i j))

def consider (s : State v) (p : α × α) : State v :=
  if h : v p.1 = v p.2 then
    letI := test s.f p.1 p.2
    if Reach s.f p.1 p.2 then s else exchange s p.1 p.2 h
  else s

variable (l : Lift.Cover α)

include l in
theorem consider_ok (s : State v) (p : α × α) :
    (∀ i j, Reach s.f i j → Reach (consider test s p).f i j) ∧
    (v p.1 = v p.2 → Reach (consider test s p).f p.1 p.2) := by
  unfold consider
  split
  · split
    · exact ⟨fun _ _ h => h, fun _ => by assumption⟩
    · rename_i no
      have join := joinSwap l.xs l.all s.bij no
      exact ⟨fun _ _ h => join.keep h,fun _ => join.link⟩
  · rename_i diff
    exact ⟨fun _ _ h => h, fun e => False.elim (diff e)⟩

include l in
theorem fold_ok (s : State v) (xs : List (α × α)) :
    let r := xs.foldl (consider test) s
    (∀ i j, Reach s.f i j → Reach r.f i j) ∧
    (∀ p ∈ xs, v p.1 = v p.2 → Reach r.f p.1 p.2) := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ _ h => h, by simp⟩
  | cons p xs ih =>
    obtain ⟨keep,link⟩ := consider_ok test l s p
    obtain ⟨later,rest⟩ := ih (consider test s p)
    refine ⟨fun i j h => later i j (keep i j h), ?_⟩
    intro q h eq
    rcases List.mem_cons.mp h with rfl | mem
    · exact later _ _ (link eq)
    · exact rest q mem eq

def scan (v : α → V) : State v :=
  (cross l l).xs.foldl (consider test) ⟨id,Bijective.id,fun _ => rfl⟩

theorem connected (v : α → V) (i j : α) (eq : v i = v j) :
    Reach (scan test l v).f i j :=
  (fold_ok test l (v := v) ⟨id,Bijective.id,fun _ => rfl⟩ (cross l l).xs).2
    (i,j) ((cross l l).all _) eq

end RotationScan

/-- The order and its inverse are both given by finite lookup tables.
The choices use the supplied edge order and equality on vertices. -/
def chooseRotation (g : E → Bool → V) [DecidableEq E] [DecidableEq V]
    (edges : Lift.Cover E) : Rotation g := by
  let l := occCover edges
  let s := RotationScan.scan (reachDec l) l (vertex g)
  let r := inverseOf l s.f s.bij
  refine ⟨tabulate l s.f, tabulate l r.val, ?_, ?_, ?_, ?_⟩
  · rw [tabulate_eq, tabulate_eq]
    exact r.property.1
  · rw [tabulate_eq, tabulate_eq]
    exact r.property.2
  · rw [tabulate_eq]
    exact s.same
  · rw [tabulate_eq]
    exact RotationScan.connected (reachDec l) l (vertex g)

#print axioms RotationScan.connected
#print axioms chooseRotation

end GraphSlots
