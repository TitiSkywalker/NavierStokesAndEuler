module
public import NavierStokes.ModulatedProfileAssembly
import NavierStokes.AnnularAuxiliary
import NavierStokes.AssembledSlowBase
import NavierStokes.NominalConeAssembly
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The axial part of the actual slow-base potential

The stream coefficients vanish in the proved heat exterior. Consequently the
anchored potential is purely axial there, and its axial projection has the
same spatial curl as the constructed slow base.
-/

noncomputable section

namespace NavierStokes.LocalHeatExterior

open Set Filter ProblemStatement
open scoped Topology ContDiff

/-- Projection of a potential onto its axial component. -/
noncomputable def axialPart (A : VelocityField) : VelocityField :=
  fun w => A w 2 • coordinateVector 2

section ActualBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

end ActualBase

end NavierStokes.LocalHeatExterior
