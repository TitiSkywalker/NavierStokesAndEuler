module

public import Euler.ParameterSobolevScaling
public import Euler.CylinderEndpointRegularity
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics
public import Euler.ParameterSobolevLinear

@[expose] public section

/-!
Scalar amplitudes for actual terminal L² data. A unit-input estimate for a
genuine linear endpoint map gives the identical coefficient/radius guard
for every nonnegative amplitude, including zero.
-/

noncomputable section

namespace EulerLpCylinderTranslation

open ContinuousLinearMap EulerLiftedGradientSpace EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K U V ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Embedding terminal data as a constant time path has block norm at most one. -/
theorem constantPath_block_le (directions : ι → LiftTangent) q
    (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a => translate P a Y))
    n a :
    block directions q (fun b => pathTranslate P b (ContinuousMap.const K Y)) n a ≤
      block directions q (fun b => translate P b Y) n a := (block_comp_clm_le directions q
      (ContinuousLinearMap.const ℝ K : CylinderL2 P U →L[ℝ] C(K,CylinderL2 P U))
      (fun b : LiftTangent => translate P b Y) hY n a).trans ((mul_le_mul_of_nonneg_right (show ‖(ContinuousLinearMap.const ℝ K : CylinderL2 P U →L[ℝ] C(K,CylinderL2 P U))‖ ≤ 1 by
      apply opNorm_le_bound _ zero_le_one
      intro u
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg u)).2 (fun _ => le_rfl)) (block_nonneg directions q _ n a)).trans_eq
    (one_mul _))

end EulerLpCylinderTranslation
