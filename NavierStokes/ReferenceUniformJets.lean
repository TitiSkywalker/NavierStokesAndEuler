module
public import NavierStokes.TransitionRamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Uniform parameter jets of the actual reference continuation -/

noncomputable section

namespace NavierStokes.ReferenceUniformJets

open Set Filter MeasureTheory ProfileHistories ReferencePath
open scoped Topology ContDiff

section NaturalReference

open NaturalProfile NaturalAxisCoefficients TransitionRamp

variable {h j σ Λ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0)

end NaturalReference

end NavierStokes.ReferenceUniformJets
