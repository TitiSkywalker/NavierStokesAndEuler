module

public import Euler.MeanMollifierLimit
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Metric

@[expose] public section

/-! Actual dilation identities for L² fields and weak harmonic scalar functions. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit
open scoped ContDiff

theorem memLp_dilation {V} [NormedAddCommGroup V]
    (f : Space → V) (hf : MemLp f 2 volume) (a : ℝ) (ha : a ≠ 0) :
    MemLp (fun x => f (a • x)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume ha) : AEStronglyMeasurable (fun x => f (a • x)) volume)).2
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).comp_smul ha

theorem lpNorm_dilation_sq {V} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : Space → V) (hf : MemLp f 2 volume) a (ha : 0 < a) :
    lpNorm (fun x => f (a • x)) 2 volume ^ 2 = (a^3)⁻¹ * lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_eq_integral_norm_sq _ (memLp_dilation f hf a ha.ne'),
    lpNorm_sq_eq_integral_norm_sq f hf]
  rw [Measure.integral_comp_smul_of_nonneg volume (‖f ·‖^2) a (hR := ha.le)]
  simp [smul_eq_mul]

/-- The distributional harmonic test identity is preserved by spatial dilation. -/
theorem scalarWeakHarmonicOn_dilation f R (hR : 0 < R)
    (hf : ScalarWeakHarmonicOn (ball (0 : Space) R) f) :
    ScalarWeakHarmonicOn (ball (0 : Space) 1) (fun x => f (R • x)) := by
  intro φ hc hs ht
  let ψ : Space → ℝ := fun y => φ (R⁻¹ • y)
  have H := hf ψ (hc.comp_smul (inv_ne_zero hR.ne') : HasCompactSupport ψ) (hs.comp (contDiff_id.const_smul R⁻¹) : ContDiff ℝ ∞ ψ) (show tsupport ψ ⊆ ball (0 : Space) R by
      intro x hx
      have hn : ‖R⁻¹ • x‖ < 1 := by
        simpa [mem_ball, dist_zero_right] using ht (tsupport_comp_subset_preimage φ (continuous_const_smul R⁻¹) hx : R⁻¹ • x ∈ tsupport φ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)] at hn
      simp [mem_ball, dist_zero_right]
      calc
        ‖x‖ = R * (R⁻¹ * ‖x‖) := by field_simp
        _ < R * 1 := mul_lt_mul_of_pos_left hn hR
        _ = R := mul_one _)
  have hΔ (x : Space) : Δ ψ x = R⁻¹ ^ 2 * Δ φ (R⁻¹ • x) :=
    laplacian_comp_const_smul φ hs R⁻¹ x
  simp_rw [hΔ] at H
  have hi := Measure.integral_comp_smul volume
    (fun x => f x * Δ φ (R⁻¹ • x)) R
  simp_rw [(fun (x : Space) ↦ show R⁻¹ • (R • x) = x by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul])] at hi
  rw [((mul_eq_zero.1 (show (R⁻¹)^2 * (∫ x, f x * Δ φ (R⁻¹ • x)) = 0 by
      rw [← integral_const_mul]
      convert H using 1
      congr 1
      funext x
      ring)).resolve_left (pow_ne_zero 2 (inv_ne_zero hR.ne')) : (∫ x, f x * Δ φ (R⁻¹ • x)) = 0), smul_zero] at hi
  exact hi

end EulerMeanHarmonic
