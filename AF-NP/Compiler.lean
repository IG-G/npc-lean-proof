import Bijection
import GraphSAT
import TableCheck
import SelectRotation
import SelectTracks

/-!
A public compiler for Section 189. Both the wiring and the physical
numbering are computed. A colouring or an assignment occurs only in a
correctness statement. The bounds below are for the number of entries.
-/
namespace Reduction
open Lift GraphSlots

variable {V E Q : Type} [DecidableEq V] [DecidableEq E] [DecidableEq Q]

def fromGraph (g : E → Bool → V) (edges : Cover E) : Target :=
  printTable edges (selectWiring g edges (chooseRotation g edges))

theorem fromGraph_correct (g : E → Bool → V) (edges : Cover E) :
    let t := fromGraph g edges
    t.degree ≤ limit edges.xs.length ∧ (Colourable g ↔ Reached t.table) :=
  print_correct edges (selectWiring g edges (chooseRotation g edges))

def fromFormula (f : GraphSAT.Formula V Q) (vars : Cover V) (clauses : Cover Q) :
    Target :=
  fromGraph (GraphSAT.graph f) (GraphSAT.edges vars clauses)

def formulaLimit (v q : Nat) := limit (3 + 3 * v + 15 * q)

/-- The only unknown on the right is an arbitrary permutation of the
printed labels. In particular, there is no restriction on its genus. -/
theorem fromFormula_correct (f : GraphSAT.Formula V Q) (vars : Cover V)
    (clauses : Cover Q) :
    let t := fromFormula f vars clauses
    t.degree ≤ formulaLimit vars.xs.length clauses.xs.length ∧
    (GraphSAT.Sat f ↔ ∃ R : Perm (Fin t.degree), ∀ i,
      t.table.f i = R.f (R.f (physical (R.f i)))) := by
  obtain ⟨le,iff⟩ := fromGraph_correct (GraphSAT.graph f) (GraphSAT.edges vars clauses)
  rw [GraphSAT.edge_count] at le
  exact ⟨le,(GraphSAT.sat_iff_colourable f).trans iff⟩

/-- A concrete input uses variable and clause numbers starting at zero. -/
def indices (n : Nat) : Cover (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

def compileSAT {v q : Nat} (f : GraphSAT.Formula (Fin v) (Fin q)) : List Nat :=
  tableEntries (fromFormula f (indices v) (indices q))

theorem compileSAT_size {v q : Nat} (f : GraphSAT.Formula (Fin v) (Fin q)) :
    0 < (compileSAT f).length ∧ (compileSAT f).length ≤ formulaLimit v q := by
  rw [compileSAT,tableEntries_length]
  have h := (fromFormula_correct f (indices v) (indices q)).1
  simp only [indices,List.length_finRange] at h
  exact ⟨(fromFormula f (indices v) (indices q)).positive,h⟩

/-- End-to-end decision equivalence, with no promise on the raw input
to Member and no auxiliary data in the compiler output. -/
theorem compileSAT_correct {v q : Nat} (f : GraphSAT.Formula (Fin v) (Fin q)) :
    GraphSAT.Sat f ↔ Member (compileSAT f) :=
  (fromFormula_correct f (indices v) (indices q)).2.trans (member_print _).symm

theorem compileSAT_check {v q : Nat} (f : GraphSAT.Formula (Fin v) (Fin q)) :
    GraphSAT.Sat f ↔ ∃ r back, verifyRows (compileSAT f) r back = true :=
  (compileSAT_correct f).trans (member_iff _)

#print axioms compileSAT_correct
#print axioms compileSAT_check
#print axioms fromGraph_correct
#print axioms fromFormula_correct
#print axioms compileSAT_size

end Reduction
