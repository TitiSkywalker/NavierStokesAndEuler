module

public import Euler.CorrectionAssemblyParity
public import Euler.CorrectionAssemblyReconstruction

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
