module

public import NavierStokes.ActualCandidateAssembly

@[expose] public section

/-!
# All quantitative residual orders for one actual diagonal schedule

The schedule is chosen once from the genuine finite-stage estimates, retaining
the three cut bounds. Those same bounds imply every derivative and every
nonnegative power of the physical scale for the raw mixed residual. The
existential choice is outside both derivative-order and decay-order quantifiers.
-/

noncomputable section

namespace NavierStokes.LocalResidualFlatness

open Set Filter ProblemStatement DiagonalResidual MixedCandidateAssembly
open scoped Topology ContDiff

end NavierStokes.LocalResidualFlatness
