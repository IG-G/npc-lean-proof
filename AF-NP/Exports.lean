import ProfileClassification
import VmpcRuns
import Forcing
import DeviationScale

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
general form, and `DeviationScale` the rescaling and the deviation
count.
-/
