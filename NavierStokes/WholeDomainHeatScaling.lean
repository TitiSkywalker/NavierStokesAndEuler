module
public import NavierStokes.WholeDomainHeatGeometry
public import NavierStokes.WholeDomainPhysicalCompact
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Exact scaling identities for the physical heat velocity and pressure -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WholeDomainHeatBounds

open ProblemStatement PhysicalWaveSum

end NavierStokes.WholeDomainHeatBounds
