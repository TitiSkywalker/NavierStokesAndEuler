module

public import Euler.MeanL2Scaling
public import Euler.MeanWeakHarmonicInterior
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Metric

@[expose] public section

/-! Scale-independent local L² control of weak harmonic fields on ordinary R³. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal

theorem weakHarmonic_pointwise_scaled u R (hR : 0 < R)
    (hu : WeakHarmonicOn (ball (0 : Space) R) u) :
    ∀ᵐ x ∂volume, x ∈ closedBall (0 : Space) (R/4) →
      ‖u x‖^2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2 := by
  simpa only [lpNorm_coe_L2] using (ae_vector_bound_of_component_bounds (u : Space → Space) (Lp.memLp u)
      (closedBall (0 : Space) (R/4)) (harmonicQuarterBallConstant * (R^3)⁻¹)
      (fun i => (fun f (hf : MemLp f 2 volume)
        R (hR : 0 < R) (hh : ScalarWeakHarmonicOn (ball (0 : Space) R) f) ↦ show ∀ᵐ x ∂volume, x ∈ closedBall (0 : Space) (R/4) →
          f x ^ 2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * lpNorm f 2 volume ^ 2 by
          filter_upwards [((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hR.ne')).ae (weakScalarHarmonic_pointwise (fun x => f (R • x))
              (memLp_dilation f hf R hR.ne') (scalarWeakHarmonicOn_dilation f R hR hh)))] with x hx
          intro hA
          have H := hx (show R⁻¹ • x ∈ closedBall (0 : Space) (1/4 : ℝ) by
              simp only [mem_closedBall, dist_zero_right] at hA ⊢
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
              calc
                R⁻¹ * ‖x‖ ≤ R⁻¹ * (R/4) := mul_le_mul_of_nonneg_left hA (inv_nonneg.2 hR.le)
                _ = 1/4 := by field_simp)
          rw [(show R • (R⁻¹ • x) = x by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]), lpNorm_dilation_sq f hf R hR] at H
          simpa only [mul_assoc] using H) (u · i)
        (scalar_component_memLp u (Lp.memLp u) i) R hR
        (scalarWeakHarmonicOn_of_vector_tests _ u hu i)))

/-- The radius R of the ambient harmonic ball cancels exactly from the local-energy estimate. -/
theorem weakHarmonic_scaled_smallBall_energy u R (hR : 0 < R)
    (hu : WeakHarmonicOn (ball (0 : Space) R) u)
    r (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) :
    localL2Energy (ball (0 : Space) (R*r)) u ≤
      weakHarmonicSmallBallConstant * r^3 * ‖u‖^2 := (localL2Energy_ball_le_of_ae_bound u
      ((harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2) (R*r) (mul_nonneg hR.le hr) (show ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Space) (R*r) →
        ‖u x‖^2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2 by
          filter_upwards [weakHarmonic_pointwise_scaled u R hR hu] with x hx
          intro hxball
          exact hx ((Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (show R*r ≤ R/4 by nlinarith))) hxball))).trans_eq (show (Real.pi * 4 / 3) * (R*r)^3 *
      ((harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2) =
      weakHarmonicSmallBallConstant * r^3 * ‖u‖^2 by
      unfold weakHarmonicSmallBallConstant
      field_simp)

end EulerMeanHarmonic
