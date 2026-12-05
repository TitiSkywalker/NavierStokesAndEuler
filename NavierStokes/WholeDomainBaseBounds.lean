import NavierStokes.WholeDomainHeatBounds
import NavierStokes.ActualBaseVelocityBounds
import NavierStokes.ActualBasePressureBounds

/-! # Whole-domain bounds for the uncut, actual slow base -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WholeDomainBaseBounds

open ProblemStatement PhysicalWaveSum WholeDomainStageBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Actual

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

end Actual

end NavierStokes.WholeDomainBaseBounds
