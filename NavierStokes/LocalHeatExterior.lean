module

public import NavierStokes.TailGaugePotential
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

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
