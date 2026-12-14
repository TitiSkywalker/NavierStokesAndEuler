module
public import NavierStokes.WholeDomainHeatGeometry
public import NavierStokes.WholeDomainPhysicalCompact
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Uniform heat jets on the normalized compact annulus -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WholeDomainHeatBounds

open ProblemStatement PhysicalWaveSum WholeDomainStageBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [CompleteSpace V]

end NavierStokes.WholeDomainHeatBounds
