import WidthPrint

/-!
The printer of the construction, at the width the construction uses.

`WidthPrint` proves that one uniform tree program prints the table of a
chart of any width; here the width is the number of sites, which is what
`ChartInput.chart` fixes. Nothing else is needed: the widened record and
the plain one carry the same chart, and their printed targets agree
because the orbit search does not depend on which decidable equality
finds a point in the list.
-/
namespace TreeTime
open Lift

namespace ChartInput

/-- The input record of `Wide` at the width of the construction. -/
def wide (z : ChartInput) : Wide := ⟨z, z.l.xs.length, z.pos⟩

theorem wide_chart (z : ChartInput) : z.wide.chart = z.chart := rfl

/-- The two records print the same target. Both sides choose a decidable
equality to search the orbit, and the choice does not matter. -/
theorem wide_target (z : ChartInput) : z.wide.target = z.target := by
  classical
  let T (d : DecidableEq z.I) : Reduction.Target :=
    ⟨(z.chart.cover z.l).xs.length,
      List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a)),
      @Lift.Chart.output z.I d z.chart z.l z.a z.full⟩
  exact congrArg T (Subsingleton.elim _ _)

end ChartInput

/-- Uniform physical numbering and table construction, independent of any solution. -/
theorem print_time {X : Type} {e : X → D} (z : X → ChartInput)
    (h : P e (fun x => (z x).code)) :
    P e (fun x => D.table (Reduction.tableEntries (z x).target)) := by
  have b := P.keys (fun x => (z x).k) (fun x => (z x).l)
    (fun x i => D.pair ((z x).k ((z x).H.f i))
      (.pair ((z x).k ((z x).J.f i)) (.num ((z x).parts i)))) h.snd
  unfold Key.pack at b
  have len := b.length
  simp only [List.length_map] at len
  exact (print_wide (fun x => (z x).wide) h len).cast
    (fun x => congrArg (fun t => D.table (Reduction.tableEntries t))
      ((z x).wide_target))

#print axioms ChartInput.wide_target
#print axioms print_time
end TreeTime
