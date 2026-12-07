module

public import Euler.CylinderAngleAverageTime
public import Euler.CylinderPotentialPath
public import Euler.CylinderSlowCurl
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Prelude

@[expose] public section

/-! The actual potential and slow curl preserve the zero angular mean required by the packet recursion. -/

noncomputable section

namespace EulerCylinderCorrectorMeanZero

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderAngleAverage
  EulerCylinderAnglePrimitive EulerCylinderPotential EulerCylinderSlowCurl
  EulerParameterWordGevrey EulerCylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

end EulerCylinderCorrectorMeanZero
