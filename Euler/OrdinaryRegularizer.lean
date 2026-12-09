module

public import Euler.OrdinaryMollifier
public import Euler.OrdinarySmoothingOperator
public import Euler.NonnegativeLogConvex
public import Euler.OrdinaryEulerRestriction
public import Euler.OrdinaryEulerUniqueness
public import Euler.OrdinaryGradientProducts
public import Euler.OrdinaryGradientStability
public import Euler.OrdinaryQuadraticStability
public import Euler.OrdinaryTransportCancellation
public import Euler.OrdinaryVariableGronwall
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.OrdinaryHelmholtzField
open EulerNoncompactTransport

@[expose] public section

/-! Actual symmetric, solenoidal smoothing operators. They converge
to Helmholtz projection, with an explicit H¹ approximation error. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerOrdinaryMollifier
open scoped ContDiff Topology

def regularizerMap (n : ℕ) : L2 →L[ℝ] L2 :=
  solenoidalProjection.comp ((mollifier n).comp solenoidalProjection)

@[simp] theorem regularizerMap_apply n u :
    regularizerMap n u=solenoidalProjection (mollify n (solenoidalProjection u)) := rfl

theorem regularizerMap_translation n a u :
    EulerMeanSolenoidal.translation a (regularizerMap n u)=
      regularizerMap n (EulerMeanSolenoidal.translation a u) := by simp [regularizerMap_apply, solenoidalProjection_translation, mollify_translation]

theorem regularizerMap_smooth n u : SmoothOrbit (regularizerMap n u) := by
  simpa [Function.comp_def,← solenoidalProjection_translation,← regularizerMap_apply] using (solenoidalProjection.contDiff.comp (mollify_smooth n (solenoidalProjection u)))

theorem regularizerMap_symmetric n u v :
    ⟪regularizerMap n u,v⟫_ℝ=⟪u,regularizerMap n v⟫_ℝ := by
  have projection_inner (u v : L2) :
      ⟪solenoidalProjection u,v⟫_ℝ=⟪u,solenoidalProjection v⟫_ℝ := solenoidalSpace.inner_starProjection_left_eq_right u v
  simp [regularizerMap_apply,projection_inner,mollify_symmetric]

theorem regularizerMap_contract n u : ‖regularizerMap n u‖ ≤ ‖u‖ :=
  (solenoidalProjection_apply_norm_le _).trans
    ((mollify_norm_le n _).trans (solenoidalProjection_apply_norm_le u))

def regularizer (n : ℕ) : SmoothingOperator where
  op := regularizerMap n
  smooth := regularizerMap_smooth n
  translation := regularizerMap_translation n
  symmetric := regularizerMap_symmetric n
  contraction := regularizerMap_contract n
  solenoidal _u := solenoidalProjection_mem _

def regularizerError (n : ℕ) : ℝ := 6*cutoffScale n

theorem regularizerError_nonneg n : 0 ≤ regularizerError n :=
  mul_nonneg (by norm_num) (cutoffScale_pos n).le

theorem regularizerError_tendsto : Tendsto regularizerError atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (6*EulerNoncompactTransport.cutoffScale ·) atTop (𝓝 (0 : ℝ))
  simpa [mul_zero] using cutoffScale_tendsto.const_mul 6

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem regularizer_error_wordBound n A M
    (hM : WordBound 1 M A) :
    ‖(regularizer n).op A.toLp-solenoidalProjection A.toLp‖ ≤ regularizerError n*M := by
  apply ((show ‖(regularizer n).op A.toLp-solenoidalProjection A.toLp‖ ≤
   (2*cutoffScale n)*‖(solenoidalField A).derivative.toLp‖ by
      change ‖solenoidalProjection (mollify n (solenoidalProjection A.toLp))-
        solenoidalProjection A.toLp‖ ≤ _
      have projection_idempotent (u : L2) :
          solenoidalProjection (solenoidalProjection u)=solenoidalProjection u := solenoidalSpace.starProjection_eq_self_iff.2 (solenoidalProjection_mem u)
      rw [(show solenoidalProjection (mollify n (solenoidalProjection A.toLp))-
          solenoidalProjection A.toLp=solenoidalProjection
            (mollify n (solenoidalProjection A.toLp)-solenoidalProjection A.toLp) by rw [map_sub,projection_idempotent])]
      apply (solenoidalProjection_apply_norm_le _).trans
      simpa [solenoidalField_toLp] using mollify_error n (solenoidalField A))).trans
  rw [← (solenoidalField A).derivative.norm_jetLp_zero,(solenoidalField A).norm_derivative_jetLp]
  exact (mul_le_mul_of_nonneg_left (wordBound_jet_norm ((fun A q M
      (hM : WordBound q M A) ↦ show WordBound q M (solenoidalField A) by
      intro k hk w
      rw [solenoidalField_word]
      exact (solenoidalProjection_apply_norm_le _).trans (hM k hk w)) A 1 M hM) (le_refl 1))
    (mul_nonneg (by norm_num) (cutoffScale_pos n).le)).trans_eq (by
      simp [regularizerError,pow_one]
      ring)

end EulerOrdinarySobolev
