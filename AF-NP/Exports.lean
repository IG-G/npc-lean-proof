import TapeTotal
import Vmpc
import Forcing

/-!
The export root.

`check_lean.py --kernels` loads this module and exports the main theorem
and the other checked statements with their transitive dependencies, so
every one of them has to be reachable from here. `TapeTotal` carries the
main theorem, `Vmpc` the correspondence with the VMPC function, and
`Forcing` the forcing observation in its general form; the last two are
leaves of the import graph that the main theorem does not depend on.
-/
