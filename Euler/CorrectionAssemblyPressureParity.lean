module
public import Euler.CorrectionAssemblyParity
public import Euler.CorrectionAssemblyReconstruction
public import Euler.CorrectionAssemblyRealizations
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Pointwise parity and canonical normalization of the assembled actual pressure. -/

noncomputable section

namespace EulerGraphPressurePotential

open EulerLiftedGradientSpace

end EulerGraphPressurePotential

namespace EulerCanonicalGraphPotential

open EulerLiftedGradientSpace

end EulerCanonicalGraphPotential

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerAllOrderCorrectionData
  EulerGraphPressurePotential EulerCanonicalGraphPotential
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

end EulerCorrectionAssembly
