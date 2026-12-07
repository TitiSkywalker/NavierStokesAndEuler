module

public import NavierStokes.SharpPhysicalLoss
public import NavierStokes.LocalPhysicalCopyBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import NavierStokes.WaveEnvelopeTransport
public import Init.Prelude

@[expose] public section

noncomputable section
namespace NavierStokes.SharpPhysicalCopyBounds
open Set Function Filter ProblemStatement PhysicalWaveSum PhysicalCopyBounds LocalPhysicalCopyBounds
open SharpPhysicalPhase SharpPhysicalCarrier
open scoped Topology ContDiff BigOperators

section WeightedInputs
open WeightedClasses
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {ι K : Type*}
  {h a b r0 Z : ℝ} {H Δ : ℕ} {f : CopyFamily H K}

end WeightedInputs
end NavierStokes.SharpPhysicalCopyBounds
