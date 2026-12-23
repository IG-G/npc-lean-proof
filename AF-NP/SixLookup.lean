import SixIndex

namespace Six

def fullTable : List Pat := table ++ Directory.data.cuts.map Prod.fst

theorem full_of_mem {p : Pat} (hp : p ∈ table) : p ∈ fullTable :=
  List.mem_append_left _ hp

namespace Check

def lookup (w : Nat) : Bool :=
  Directory.search w Directory.data || table.any (fun p => key p == w)

theorem lookup_mem (w : Nat) (h : lookup w = true) :
    ∃ p ∈ fullTable, key p = w := by
  rcases Bool.or_eq_true_iff.mp h with e|e
  · obtain ⟨p,hp,eq⟩ := Directory.search_mem w _ e
    exact ⟨p,List.mem_append_right _ hp,eq⟩
  · obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp e
    exact ⟨p,full_of_mem hp,beq_iff_eq.mp eq⟩

#print axioms lookup_mem
end Check
end Six
