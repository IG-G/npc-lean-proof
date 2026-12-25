import CountSize
import CountGraph
import CountPalette
import CountClauses
import BinaryCompleteness

/-!
Count the full fibre of the printed network reduction. The clause order
forces every auxiliary name. The remaining choices are the six palettes,
one bit per test triangle and one bit per graph vertex.
-/
namespace Count
open Reduction GraphSAT GraphSlots

private def rowsIso (c : List Nat) {n : Nat} (len : c.length = n)
    (pos : 0 < n) (f : Fin n → Fin n)
    (get : ∀ i : Fin n, c[i.val]'(by rw [len]; exact i.isLt) = (f i).val) :
    Iso (RowSol c) (Lift.Solutions f Lift.physical) := by
  subst n
  exact ⟨fun x => ⟨x.val,fun i => Fin.ext ((get i).symm.trans (x.property.2 i))⟩,
    fun y => ⟨y.val,pos,fun i => (get i).trans (congrArg Fin.val (y.property i))⟩,
    fun _ => rfl,fun _ => rfl⟩

/-- Printing the forward table preserves every permutation solution. -/
def printedIso (t : Target) :
    Iso (RowSol (tableEntries t)) (Lift.Solutions t.table.f Lift.physical) :=
  rowsIso _ (tableEntries_length t) t.positive t.table.f (tableEntries_get t)

private def permIso (A : Type) :
    Iso {p : (A → A) × (A → A) // (∀ i, p.2 (p.1 i) = i) ∧ (∀ i, p.1 (p.2 i) = i)}
      (Lift.Perm A) where
  toFun p := ⟨p.val.1,p.val.2,p.property.1,p.property.2⟩
  invFun r := ⟨(r.f,r.g),r.left,r.right⟩
  left _ := rfl
  right _ := rfl

theorem printed_size (t : Target) :
    Size (RowSol (tableEntries t)) (card (Lift.Solutions t.table.f Lift.physical)) := by
  have maps := (size_fin t.degree).arr (size_fin t.degree)
  have perms := ((maps.prod maps).part _).congr (permIso (Fin t.degree))
  exact (perms.part _).congr (printedIso t).symm

def exponent (a : TreeTime.Net) : Nat :=
  3 + 2 * a.wires.xs.length + 30 * a.gates.xs.length

private theorem bit_count (a : TreeTime.Net) :
    (cross (formula a).clauses bits).xs.length +
      (vertices (formula a).vars (formula a).clauses).xs.length = exponent a := by
  rw [cross_length, vertex_count]
  change (CircuitSAT.Network.clauses a.gates).xs.length * 2 +
    (3 + 2 * a.wires.xs.length + 8 * (CircuitSAT.Network.clauses a.gates).xs.length) = _
  rw [CircuitSAT.Network.clause_count, exponent]
  omega

/-- The multiplicity is uniform over all network labellings, including
for networks with repeated wires, unused wires or no satisfying labelling. -/
theorem table_factor (a : TreeTime.Net)
    (u : Wiring (graph (formula a).f)) :
    let t := target (edges (formula a).vars (formula a).clauses) u
    Size (RowSol (tableEntries t)) (card (Labellings a) * (6 * 2^exponent a)) := by
  let c := formula a
  let l := edges c.vars c.clauses
  have names := (size_net a).congr (testsIso a).symm
  have choices := (size_fin 6).prod (size_bits (cross c.clauses bits))
  have proper := (names.prod choices).congr (paletteIso c.f).symm
  have whole := (proper.prod (size_bits (vertices c.vars c.clauses))).congr (graphIso c.f l u).symm
  have printed := whole.congr (printedIso (target l u)).symm
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, bit_count] at printed
  exact printed

#print axioms printedIso
#print axioms printed_size
#print axioms table_factor
end Count
