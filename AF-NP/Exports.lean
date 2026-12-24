import ProfileClassification
import VmpcRuns
import Forcing
import DeviationScale
import ScaledComplete
import Compiler
import SelectTracks

/-!
The export root.

`check_lean.py --kernels` loads this module and exports the published
conclusions with their transitive dependencies, so every statement a
paper marks as machine-checked has to be reachable from here. The
modules below are otherwise leaves of the import graph: nothing in the
main proof depends on them, and before this module existed they were
compiled and axiom-checked but never submitted to the external checkers.

`ProfileClassification` carries the decision and counting proofs,
`VmpcRuns` the correspondence with the VMPC function and the run
structure of the deviation, `Forcing` the forcing observation in its
general form, `DeviationScale` the rescaling and the deviation count,
`ScaledComplete` the completeness of the language restricted by a
sublinear bound on the deviation, with the printer at a computed width
and the program that measures the deviation of a table, and `Compiler`
and `SelectTracks` the two statements the decision paper names for the
3-SAT compiler and for the choice of a wiring, neither of which the main
theorem depends on.
-/
