/-
Shared interface for simultaneous cycle completion in Sections 174-176 of
alternative-reduction.md. Composition is from right to left.
Lean 4.36.0, default imports.
-/
namespace Completion

variable {α β : Type}

def Bijective (f : α → β) := Function.Injective f ∧ Function.Surjective f

inductive Reach (f : α → α) (x : α) : α → Prop where
  | refl : Reach f x x
  | step {y : α} : Reach f x y → Reach f x (f y)

def Full (f : α → α) := ∀ i j, Reach f i j

theorem Reach.trans {f : α → α} {x y z : α} (h : Reach f x y)
    (k : Reach f y z) : Reach f x z := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih.step

end Completion
