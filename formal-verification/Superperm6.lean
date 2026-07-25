import Superperm6.Basic
import Superperm6.Path
import Superperm6.Normalization
import Superperm6.Witness
import Superperm6.Frontier
import Superperm6.GraphRank
import Superperm6.Orbit
import Superperm6.Registry
import Superperm6.Euler
import Superperm6.Structural
import Superperm6.FirstReturn
import Superperm6.PermutationMap
import Superperm6.Section4
import Superperm6.Rows
import Superperm6.Section5Core
import Superperm6.Consequences
import Superperm6.LowerBoundBoundary
import Superperm6.Main

/-!
# Formal verification of the six-symbol argument

The files imported here carry the whole proof of `s(6) = 872`: the
route-to-registry reduction of Sections 2--4, the Section 5 cover bridge, and
the assembly of both bounds in `Main`.  The Section 6--7 eliminations that
close the lower bound are proved in the companion `Section57Closure` library
and consumed by `LowerBoundBoundary`.  Nothing here is admitted.
-/
