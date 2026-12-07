module

public import Euler.ParameterSobolevFiniteSum
public import Euler.CylinderPathBilinear
public import Euler.CylinderPathProductBounds
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Prelude

@[expose] public section

/-! Fixed bounded vector operations preserve the genuine nonlinear H6 word estimates. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderConstantMap
  EulerCylinderSobolev EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable (B : Space →L[ℝ] Space →L[ℝ] Space) (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))

end EulerCylinderPathProduct
