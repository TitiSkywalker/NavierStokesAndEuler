module
public import NavierStokes.LocalAngularGrowth
public import NavierStokes.LocalHeatExterior
public import NavierStokes.LocalAngularScalar
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The local paper's potential representation

The selected construction stores the base swirl in an axial potential.
Moving that axial component into the direct angular field preserves the
velocity and gives the paper's vanishing vector potential in the heat exterior.
-/

noncomputable section

namespace NavierStokes.LocalPotentialRebundle

open Set Filter ProblemStatement CorrectionInitialization
open scoped Topology ContDiff

abbrev basePotential : VelocityField :=
  TailGaugePotential.finalPotential ActualPrimary.certificate ActualPrimary.modulation
    ActualPrimary.upper ActualCandidateConstruction.selectedBudget

private def removedPotential : VelocityField := LocalHeatExterior.axialPart basePotential

private def potential (a : ℕ → ℕ) : VelocityField :=
  fun w => LocalAngularGrowth.selectedPotential a w - removedPotential w

private def direct (a : ℕ → ℕ) : VelocityField :=
  fun w => LocalAngularGrowth.selectedDirect a w + SpatialCurl.spatialCurl removedPotential w

private def pressure (a : ℕ → ℕ) : PressureField :=
  SolenoidalDiagonal.potentialSum (fun j => (a j : ℝ))
    (PhysicalWaveSum.physicalQ ActualPrimary.h) ActualCandidateAssembly.selectedPressureStages

private def velocity (a : ℕ → ℕ) : VelocityField :=
  MixedPeriodicAssembly.velocity (potential a) (direct a)

end NavierStokes.LocalPotentialRebundle
