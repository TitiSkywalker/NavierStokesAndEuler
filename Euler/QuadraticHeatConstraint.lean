module

public import Euler.DivergenceFreeHeat
public import Euler.QuadraticHeatLocal
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Prelude

@[expose] public section

/-! The local quadratic heat construction preserves the actual lifted divergence constraint. -/

noncomputable section

namespace EulerQuadraticSource

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerDivergenceFreeHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance constraintSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance constraintSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

end EulerQuadraticSource
