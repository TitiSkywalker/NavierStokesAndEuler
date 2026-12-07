module

public import Euler.SobolevPointMultiplication
public import Euler.CorrectionAssemblyReconstruction
public import Euler.InviscidSobolevEvolution

@[expose] public section

/-! Genuine pointwise time differentiation of the generically assembled correction. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerCorrectionOperators EulerVolterraConvolution EulerSobolevPointEvaluation
  EulerSobolevJointEvaluation EulerSobolevPointMultiplication EulerSobolevCoefficientPressure
  EulerQuadraticSourceLimit EulerInviscidSobolevEvolution

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

end EulerCorrectionAssembly
