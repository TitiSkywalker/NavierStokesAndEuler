module
public import NavierStokes.ReferenceUniformStocks
public import NavierStokes.AppendixJoiningResults
public import NavierStokes.ClosedIntervalJetAlgebra
public import NavierStokes.FlatZeroExtension
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # The literal linear joining-width estimate at the actual held endpoint -/

noncomputable section

namespace NavierStokes.ReferenceEndpointRate

open Set Filter ProfileHistories ReferencePath NaturalProfile NaturalAxisCoefficients
open ReferenceUniformStocks ReferenceUniformJets TransitionRamp ClosedIntervalJetAlgebra StressActivation
open scoped Topology ContDiff

variable {h j σ Λ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (hΛ : 0 < Λ) (hP0 : ContDiff ℝ ∞ P0)
    (hs : NaturalAxisRange.Parameters h j)

end NavierStokes.ReferenceEndpointRate
