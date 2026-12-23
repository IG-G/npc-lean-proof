import SixCode
import SixTable

/-! Binary search supplies a candidate record. Membership uses the
actual key of that record and requires no search-tree invariant. -/
namespace Six

inductive Directory where
  | nil
  | node (pivot : Nat) (words : List Nat) (y : List Int) (left right : Directory)

namespace Directory

private def word : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else (x % 16) :: word n (x / 16)

def entry (w : Nat) (ws : List Nat) : Pat :=
  ⟨(List.range 12).map fun i => Check.get w i / 3,
   (List.range 12).map fun i => (Check.get w i + 2) % 3 + 1,
   ws.map (word 36)⟩

def cuts : Directory → List (Pat × List Int)
  | .nil => []
  | .node k ws y l r => (entry k ws, y) :: (cuts l ++ cuts r)

def search (w : Nat) : Directory → Bool
  | .nil => false
  | .node k ws _ l r =>
    if w == k then Check.key (entry k ws) == w
    else if w < k then search w l else search w r

theorem search_mem (w : Nat) (d : Directory) (h : search w d = true) :
    ∃ p ∈ d.cuts.map Prod.fst, Check.key p = w := by
  induction d with
  | nil => contradiction
  | node k ws y l r hl hr =>
    rw [search] at h
    simp only [cuts,List.map_cons,List.map_append,List.mem_cons,List.mem_append]
    split at h
    · exact ⟨_,Or.inl rfl,beq_iff_eq.mp h⟩
    split at h
    · obtain ⟨p,hp,he⟩ := hl h
      exact ⟨p,Or.inr (Or.inl hp),he⟩
    · obtain ⟨p,hp,he⟩ := hr h
      exact ⟨p,Or.inr (Or.inr hp),he⟩

def check (test : Pat → List Int → Bool) : Directory → Bool
  | .nil => true
  | .node k ws y l r => test (entry k ws) y && check test l && check test r

theorem of_check {test : Pat → List Int → Bool} (d : Directory) (h : check test d = true)
    (p : Pat) (y : List Int) (m : (p,y) ∈ d.cuts) : test p y = true := by
  induction d with
  | nil => contradiction
  | node k ws v l r hl hr =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
    simp only [cuts,List.mem_cons,List.mem_append,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩ | ml | mr
    · exact h.1.1
    · exact hl h.1.2 ml
    · exact hr h.2 mr

end Directory
end Six
