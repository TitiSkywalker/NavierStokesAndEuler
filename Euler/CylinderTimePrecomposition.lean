module

public import Euler.CylinderScalarTime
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
open ContinuousMap

@[expose] public section

/-! Time restriction and changes of time variable commute with actual smooth cylinder representatives. -/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerCylinderScalarPrimitive EulerMetricTransport EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K L : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]

section Paths

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem timeComp_orbit_contDiff (p : C(K,CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (pathTranslate P · p)) (φ : C(L,K)) :
    ContDiff ℝ ∞ (pathTranslate P · (p.comp φ)) :=
  (compCLM ℝ (CylinderL2 P V) φ).contDiff.comp hp

theorem timeComp_norm (φ : C(L,K)) :
    ‖compCLM ℝ (CylinderL2 P V) φ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  simp only [one_mul]
  apply (norm_le _ (norm_nonneg p)).2
  intro t
  exact p.norm_coe_le_norm (φ t)

theorem timeComp_block_le {ι} [Fintype ι] (directions : ι → LiftTangent) q
    (p : C(K,CylinderL2 P V)) (hp : ContDiff ℝ ∞ (pathTranslate P · p))
    (φ : C(L,K)) n a :
    block directions q (pathTranslate P · (p.comp φ)) n a ≤
      block directions q (pathTranslate P · p) n a :=
  (block_comp_clm_le directions q (compCLM ℝ (CylinderL2 P V) φ) _ hp n a).trans
    ((mul_le_mul_of_nonneg_right (timeComp_norm P φ) (block_nonneg directions q _ n a)).trans_eq
      (one_mul _))

end Paths

theorem pointField_timeComp (p : C(K,CylinderL2 P Space))
    (hp : ContDiff ℝ ∞ (pathTranslate P · p)) φ (t : L) :
    pointField P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t = pointField P p hp (φ t) := by aesop

end EulerLpCylinderTranslation
