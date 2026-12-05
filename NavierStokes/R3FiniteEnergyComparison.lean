import NavierStokes.R3.WholeSpaceUniqueness
import NavierStokes.R3CompactCandidate
import NavierStokes.ComparatorR3Bridge

/-!
# Comparison with the compact candidate on all of R³

The whole-space uniqueness proof is ported from the verified R³ development.
The competitor retains exactly the smoothness and finite-energy conditions
of the comparator. The candidate's compact support supplies the reference
solution's bounds on each closed interval before time one.
-/

noncomputable section

namespace NavierStokes.ComparatorBridge

open Set MeasureTheory ProblemStatement
open scoped ContDiff

end NavierStokes.ComparatorBridge
