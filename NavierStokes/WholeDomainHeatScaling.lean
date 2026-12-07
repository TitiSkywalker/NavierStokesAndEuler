module

public import NavierStokes.WholeDomainHeatGeometry

@[expose] public section

/-! # Exact scaling identities for the physical heat velocity and pressure -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WholeDomainHeatBounds
open scoped Topology ContDiff BigOperators

open ProblemStatement PhysicalWaveSum

end NavierStokes.WholeDomainHeatBounds
