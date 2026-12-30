module
public import NavierStokes.R3.H3Transport
public import NavierStokes.R3.ComparisonGronwall
public import NavierStokes.R3.H3Products
public import NavierStokes.R3.H3UniformApproximation
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Difference energy for ordinary H³ fields

The time derivative is a derivative in the L² Hilbert space. Spatial
integration by parts uses the actual weak derivative approximations.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison

open NavierStokes.ProblemStatement

end NavierStokesR3.H3Comparison
