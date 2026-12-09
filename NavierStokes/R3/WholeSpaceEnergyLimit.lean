module

public import NavierStokes.R3.ComparisonGronwall
public import NavierStokes.R3.ComparisonCutoffs
public import NavierStokes.R3.ComparisonFiniteEnergy
public import NavierStokes.R3.LocalizedDifferenceEnergy
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Removing the spatial energy cutoff

At a fixed time, square integrability gives an integrable dominating function.
This module removes the cutoff only after that hypothesis has been supplied.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.WholeSpaceEnergyLimit
open scoped Topology ContDiff

open ProblemStatement Comparison ComparisonCutoffs

/-- The final scalar and cutoff step of uniqueness. The differential estimate
is an explicit input here; deriving it from the PDE and pressure is separate. -/
theorem eq_zero_of_weighted_rate_bound {w : VelocityField} {T K C R₀ : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hw : ContDiffOn ℝ ∞ w (slab 0 T))
    (hi : ∀ t ∈ Icc (0 : ℝ) T, SquareIntegrableAtTime w t)
    (hzero : ∀ x : Space, w (0, x) = 0)
    (hrate : ∀ R : ℝ, max 1 R₀ ≤ R → ∀ t ∈ Ioo (0 : ℝ) T,
      weightedEnergyRate (weight R) w t ≤ K * weightedEnergy (weight R) w t + C / R) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, w (t, x) = 0 := by
  intro t ht
  have hs := NavierStokes.PeriodicUniqueness.spatial_smooth hw ht
  have eq_zero_of_radius_bound {w : Space → Space} (hw : Continuous w)
      (hi : Integrable (fun x : Space => ‖w x‖ ^ 2)) {D R₀ : ℝ}
      (hB : ∀ R : ℝ, max 1 R₀ ≤ R →
        (∫ x : Space, weight R x * ‖w x‖ ^ 2) ≤ D / R) :
      ∀ x : Space, w x = 0 := by
    have hz : Tendsto (fun R : ℝ => D / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => D) atTop (𝓝 D)).mul
          (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
    have hle : l2Sq w ≤ 0 :=
      le_of_tendsto_of_tendsto (show Tendsto (fun R : ℝ => ∫ x : Space, weight R x * ‖w x‖ ^ 2)
      atTop (𝓝 (l2Sq w)) by
          apply tendsto_integral_filter_of_dominated_convergence (fun x : Space => ‖w x‖ ^ 2)
          · exact Eventually.of_forall fun R =>
              ((weight_smooth R).continuous.mul (hw.norm.pow 2)).aestronglyMeasurable
          · exact Eventually.of_forall fun R => Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg R x) (sq_nonneg _))]
              exact mul_le_of_le_one_left (sq_nonneg _) (weight_le_one R x)
          · exact hi
          · exact Eventually.of_forall fun x => by
              have h := ((cutoff_tendsto_one x).pow 8).mul_const (‖w x‖ ^ 2)
              simpa [weight, one_pow, one_mul] using h) hz (eventually_atTop.2 ⟨max 1 R₀, hB⟩)
    exact (fun {w : Space → Space} (hw : Continuous w)
        (hi : Integrable (fun x : Space => ‖w x‖ ^ 2)) (hz : l2Sq w = 0) ↦ show ∀ x : Space, w x = 0 by
        have hae : (fun x : Space => ‖w x‖ ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).1 hz
        have heq : (fun x : Space => ‖w x‖ ^ 2) = (fun _ : Space => (0 : ℝ)) :=
          Measure.eq_of_ae_eq hae (hw.norm.pow 2) continuous_const
        intro x
        have hx : ‖w x‖ ^ 2 = 0 := congrFun heq x
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hx)) hw hi
      (le_antisymm hle (integral_nonneg fun x => sq_nonneg _))
  apply eq_zero_of_radius_bound hs.continuous (hi t ht)
    (D := C * T * Real.exp (K * T)) (R₀ := R₀)
  intro R hR
  have hA : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  exact ComparisonGronwall.le_div_radius_of_deriv_le hT hK hC hA (LocalizedDifferenceEnergy.weightedEnergy_continuousOn
      (weight_smooth R).continuous (weight_hasCompactSupport hA) hw) (show weightedEnergy (weight R) w 0 = 0 by simp [weightedEnergy, hzero])
    (fun s hs => LocalizedDifferenceEnergy.weightedEnergy_hasDerivAt
      (weight_smooth R) (weight_hasCompactSupport hA) hw hs)
    (hrate R hR) t ht

end NavierStokesR3.WholeSpaceEnergyLimit
