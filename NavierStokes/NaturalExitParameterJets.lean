import NavierStokes.TransitionRamp
import NavierStokes.SharpPhaseJetAlgebra

noncomputable section

namespace NavierStokes.NaturalExitParameterJets

open Set NaturalProfile NaturalAxisCoefficients NaturalAxisBridge NaturalEntrance ReferencePath
open scoped ContDiff Topology

variable {h j σ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0)

def u {Λ C : ℝ} (E : CoefficientProfile d Λ C) (Y η : ℝ) : ℝ :=
  AxisEvaluation.profile window d.coefficients.epsilon E.coefficients.2 (Y, η)

end NavierStokes.NaturalExitParameterJets
