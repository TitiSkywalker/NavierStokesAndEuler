module
import Euler.ClassicalPressureCurl
import Euler.CylinderScalarPrimitive
public import Euler.CylinderTimeRegularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Euler.CylinderAnglePrimitive
import Euler.CylinderConstantMap
import Euler.CylinderOrbitSobolev
import Euler.InjectivePathDerivativeWithin
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) (φ : C(L,K)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (p.comp φ)) :=
  (ContinuousMap.compCLM ℝ (CylinderL2 P V) φ).contDiff.comp hp

theorem timeComp_norm (φ : C(L,K)) :
    ‖ContinuousMap.compCLM ℝ (CylinderL2 P V) φ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg p)).2
  intro t
  exact p.norm_coe_le_norm (φ t)

theorem timeComp_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (p : C(K,CylinderL2 P V)) (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    (φ : C(L,K)) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b (p.comp φ)) n a ≤
      block directions q (fun b => pathTranslate P b p) n a :=
  (block_comp_clm_le directions q (ContinuousMap.compCLM ℝ (CylinderL2 P V) φ) _ hp n a).trans
    ((mul_le_mul_of_nonneg_right (timeComp_norm P φ) (block_nonneg directions q _ n a)).trans_eq
      (one_mul _))

end Paths

theorem pointField_timeComp (p : C(K,CylinderL2 P Space))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) (φ : C(L,K)) (t : L) :
    pointField P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t = pointField P p hp (φ t) := by
  apply Measure.eq_of_ae_eq
    ((pointField_ae P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t).symm.trans
      (pointField_ae P p hp (φ t)))
  · exact smoothField_continuous P _ (pointField_smooth P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t)
  · exact smoothField_continuous P _ (pointField_smooth P p hp (φ t))

end EulerLpCylinderTranslation
