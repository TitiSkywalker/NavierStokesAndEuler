module
public import NavierStokes.CommonCoverWithin
public import NavierStokes.ParticularWaveBounds
public import NavierStokes.CurlGeometry
public import NavierStokes.FlatZeroExtension
public import NavierStokes.Flatness
public import NavierStokes.HarmonicFields
public import NavierStokes.LocalAxisymmetricResidual
public import NavierStokes.MeanResidual
public import NavierStokes.ResidualCalculus
public import NavierStokes.ResidualRegularity
public import NavierStokes.ResidualStability
public import NavierStokes.SignedCovariance
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # One-sided jets of the actual particular velocity and pressure -/

noncomputable section

namespace NavierStokes.ParticularWaveBounds

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace
open CommonCoverSolve TorusInverse

section Real

variable {P H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end Real

section Complex

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

end Complex

end NavierStokes.ParticularWaveBounds
