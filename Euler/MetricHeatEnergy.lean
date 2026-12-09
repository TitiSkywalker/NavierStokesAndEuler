module

public import Euler.EulerProof
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Dissipation of the genuine cylinder Laplacian in a variable positive metric. -/

noncomputable section

namespace EulerMetricHeatEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLiftedWeakDerivative EulerLiftedPressure
  EulerPressureSpatialRegularity EulerSpatialSobolevInverse EulerCylinderSobolev
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual multiplier by a directional derivative of a smooth metric coefficient. -/
def directionalCoefficientOperator (K : SmoothCoefficient period) (a : LiftTangent) :
    LiftL2 period →L[ℝ] LiftL2 period :=
  coefficientOperator (translatedCoefficientDerivative period a K.coefficient 0)
    (translatedCoefficientDerivative_measurable period a K.coefficient K.smooth)
    (K.firstBound * ‖a‖₊)
    (translatedCoefficientDerivative_bound period a K.coefficient K.firstBound K.norm_first ·)

/-- The actual cylinder Laplacian assembled from strong second coordinate derivatives. -/
def jetLaplacian {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f) : LiftL2 period :=
  ∑ i, J.word (fun _ : Fin 2 => i)

/-- The L² metric heat estimate for an actual second-order cylinder jet. -/
theorem metric_heat_bound (K : SmoothCoefficient period) f
    (J : SpatialJet period standardDirection 2 f) c (hc : 0 < c)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K.coefficient x v, v⟫_ℝ) :
    ⟪K.operator f, jetLaplacian period J⟫_ℝ ≤
      -(c ^ 2 / 2) * ∑ i, ‖J.word (fun _ : Fin 1 => i)‖ ^ 2 +
      (2 * (K.firstBound : ℝ) ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by
  have hB := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 4))) =>
    (fun K a
      (f f' f'' : LiftL2 period)
      (hf : HasDerivAt (fun t => translation period (translationPath period a t) f) f' 0)
      (hf' : HasDerivAt (fun t => translation period (translationPath period a t) f') f'' 0)
      c (hc : 0 < c)
      (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K.coefficient x v, v⟫_ℝ) ↦ show ⟪K.operator f, f''⟫_ℝ ≤ -(c ^ 2 / 2) * ‖f'‖ ^ 2 +
        (((K.firstBound : ℝ) * ‖a‖) ^ 2 / (2 * c ^ 2)) * ‖f‖ ^ 2 by
        rw [(show ⟪K.operator f, f''⟫_ℝ = -⟪K.operator f', f'⟫_ℝ -
         ⟪directionalCoefficientOperator period K a f, f'⟫_ℝ by
            have h := translation_derivative_pairing period a (K.operator f)
              (K.operator f' + directionalCoefficientOperator period K a f) f' f''
              ((show HasDerivAt (fun t => translation period (translationPath period a t) (K.operator f))
             (K.operator f' + directionalCoefficientOperator period K a f) 0 by
                  have hA := (K.operator_translation_hasDerivAt a).clm_apply hf
                  rw [(show (fun t => coefficientOperator
                      (translatedCoefficient period (translationPath period a t) K.coefficient)
                      (translatedCoefficient_measurable period (translationPath period a t) K.coefficient K.measurable)
                      K.bound (fun x => K.norm_bound (x + translationPath period a t))
                      (translation period (translationPath period a t) f)) =
                      fun t => translation period (translationPath period a t) (K.operator f) by
                      funext t
                      exact (coefficientOperator_translation period (translationPath period a t) K.coefficient
                        K.measurable K.bound K.norm_bound f).symm)] at hA
                  rw [(show coefficientOperator
                      (translatedCoefficient period (translationPath period a 0) K.coefficient)
                      (translatedCoefficient_measurable period (translationPath period a 0) K.coefficient K.measurable)
                      K.bound (fun x => K.norm_bound (x + translationPath period a 0)) = K.operator by
                      apply ContinuousLinearMap.ext
                      intro u
                      apply Lp.ext
                      filter_upwards [coefficientOperator_ae
                        (translatedCoefficient period (translationPath period a 0) K.coefficient)
                        (translatedCoefficient_measurable period (translationPath period a 0) K.coefficient K.measurable)
                        K.bound (fun x => K.norm_bound (x + translationPath period a 0)) u,
                        K.operator_ae u] with x hx hy
                      rw [hx, hy]
                      simp [translatedCoefficient])] at hA
                  simp only [translationPath_zero, translation_zero] at hA
                  convert hA using 1
                  · rfl
                  · rfl
                  · apply add_comm _ _)) hf'
            rw [inner_add_left] at h
            linarith)]
        have hD : c ^ 2 * ‖f'‖ ^ 2 ≤ ⟪K.operator f', f'⟫_ℝ :=
          coefficientOperator_coercive K.coefficient K.measurable K.bound K.norm_bound (c ^ 2) hpos f'
        have hC : -⟪directionalCoefficientOperator period K a f, f'⟫_ℝ ≤
            ((K.firstBound : ℝ) * ‖a‖) * ‖f‖ * ‖f'‖ := by
          have h := norm_inner_le_norm (𝕜 := ℝ) (directionalCoefficientOperator period K a f) f'
          rw [Real.norm_eq_abs] at h
          exact (neg_le_abs ⟪directionalCoefficientOperator period K a f, f'⟫_ℝ).trans (h.trans (mul_le_mul_of_nonneg_right ((show ‖directionalCoefficientOperator period K a f‖ ≤ (K.firstBound : ℝ) * ‖a‖ * ‖f‖ by
                exact ((directionalCoefficientOperator period K a).le_opNorm f).trans
                  (mul_le_mul_of_nonneg_right (show ‖directionalCoefficientOperator period K a‖ ≤ (K.firstBound : ℝ) * ‖a‖ by
                      simpa only [directionalCoefficientOperator, NNReal.coe_mul, coe_nnnorm] using (coefficientOperator_norm_le (translatedCoefficientDerivative period a K.coefficient 0)
                          (translatedCoefficientDerivative_measurable period a K.coefficient K.smooth)
                          (K.firstBound * ‖a‖₊)
                          (translatedCoefficientDerivative_bound period a K.coefficient K.firstBound K.norm_first ·))) (norm_nonneg f))))
              (norm_nonneg f')))
        have hy := (fun (c D x y : ℝ) (hc : 0 < c) ↦ show D * x * y ≤ (c ^ 2 / 2) * y ^ 2 + (D ^ 2 / (2 * c ^ 2)) * x ^ 2 by
            have h := div_nonneg (sq_nonneg (c ^ 2 * y - D * x)) (show 0 < 2 * c ^ 2 by positivity).le
            rw [← (show (c ^ 2 / 2) * y ^ 2 + (D ^ 2 / (2 * c ^ 2)) * x ^ 2 - D * x * y =
                (c ^ 2 * y - D * x) ^ 2 / (2 * c ^ 2) by
                field_simp
                ring)] at h
            linarith) c ((K.firstBound : ℝ) * ‖a‖) ‖f‖ ‖f'‖ hc
        linarith) K (standardDirection i) f
      (J.word (fun _ => i)) (J.word (fun _ => i)) ((fun i ↦ show HasDerivAt
      (fun t => translation period (translationPath period (standardDirection i) t) f)
      (J.word (fun _ => i)) 0 by
          simpa only [SpatialJet.word_zero, (show Fin.cons i (Fin.elim0 : Fin 0 → Fin 4) = (fun _ => i) by
              funext j
              fin_cases j
              rfl)] using
            J.word_hasDerivAt (by omega : 0 < 2) (Fin.elim0 : Fin 0 → Fin 4) i) i) ((fun i ↦ show HasDerivAt
      (fun t => translation period (translationPath period (standardDirection i) t)
        (J.word (fun _ => i))) (J.word (fun _ => i)) 0 by
          convert J.word_hasDerivAt (by omega : 1 < 2) (fun _ => i) i using 1
          congr 1
          funext j
          cases j using Fin.cases <;> rfl) i) c hc hpos)
  simp only [(fun i ↦ show ‖standardDirection i‖ = 1 by cases i using Fin.cases <;> simp [Prod.norm_def]), mul_one] at hB
  simp only [jetLaplacian, inner_sum, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hB ⊢
  simpa only [Nat.cast_ofNat, (show (K.firstBound : ℝ) ^ 2 / (2 * c ^ 2) * ((4 : ℝ) * ‖f‖ ^ 2) =
      (2 * (K.firstBound : ℝ) ^ 2 / c ^ 2) * ‖f‖ ^ 2 by ring)] using hB

end EulerMetricHeatEnergy
