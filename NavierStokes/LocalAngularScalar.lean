module

public import NavierStokes.LocalAngularGrowth

@[expose] public section

/-!
# A scalar representation of the selected direct angular field

The same locally finite cutoffs can be summed as scalar cylindrical
coefficients. The resulting scalar is independent of the polar angle, and
its angular vector field is the actual selected direct sum.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.LocalAngularScalar
open scoped Topology

open ProblemStatement DirectAngularDiagonal CorrectionInitialization

end NavierStokes.LocalAngularScalar
