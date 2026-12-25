import Compiler

/-! A small executable check. Use the complete compiler on a graph with
no edges, so materialising the entire output takes little memory. -/
namespace Reduction

-- A nontrivial inverse pair and five ways to fail the raw checks.
#guard verifyRows [2,0,1] [1,2,0] [2,0,1]
#guard !verifyRows [2,0,1] [1,2,0] [1,2,0]
#guard !verifyRows [2,0,1] [1,2] [2,0,1]
#guard !verifyRows [2,0,1] [1,2,3] [2,0,1]
#guard !verifyRows [2,0,0] [1,2,0] [2,0,1]
#guard !verifyRows [] [] []

private def smoke : IO Unit := do
  let g : Fin 0 → Bool → Bool := fun i => Fin.elim0 i
  let t := fromGraph g (indices 0)
  let c := tableEntries t
  unless c.length == 21792 && c.sum == t.degree * (t.degree - 1) / 2 do
    throw <| IO.userError "Unexpected edgeless table"
  unless (List.finRange t.degree).all (fun i => t.table.g (t.table.f i) == i) do
    throw <| IO.userError "The printed table failed the inverse check"
  IO.println s!"Edgeless graph, {c.length} entries, all inverse checks passed"

#eval smoke
end Reduction
