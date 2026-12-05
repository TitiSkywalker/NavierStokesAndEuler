import NavierStokes.ActualBaseVelocityBounds
import NavierStokes.WholeDomainHeatBounds

/-! Fixed polynomial losses for the actual slow pressure. -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace NavierStokes.ActualBasePressureBounds

open ProblemStatement SlowBorelBase BaseResidual DiagonalResidual ActualBaseVelocityBounds

section Actual

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

end Actual

end NavierStokes.ActualBasePressureBounds
