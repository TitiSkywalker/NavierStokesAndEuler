module

public import NavierStokes.HolomorphicFamilyAnalytic
public import NavierStokes.AxisAnalyticRadialSeries
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! # Joint real analyticity of the actual evaluated axis profiles

A geometrically convergent radial series takes values in the Banach space of
holomorphic parameter-disk functions. Fixed-contour Cauchy evaluation gives
joint analyticity; termwise real agreement identifies the constructed profile.
-/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates
open NavierStokes.AxisEvaluation NavierStokes.AxisHolomorphic NavierStokes.CauchyRestriction

namespace NavierStokes.AxisJointAnalytic
open scoped Topology

private theorem ratio_lt_one {R s : ℝ} (hR : 1 ≤ R) (hs : R / 20 < s) :
    R * (1 / 20 / s) < 1 := by
  have hs0 : 0 < s := lt_trans (by positivity : 0 < R / 20) hs
  calc
    R * (1 / 20 / s) = R / 20 / s := by ring
    _ < 1 := (div_lt_one hs0).mpr hs

private theorem term_bound {R s C : ℝ} (hR : 0 ≤ R) (_hC : 0 ≤ C) (_hs : 0 < s)
    {Y z : ℂ} (hY : ‖Y‖ ≤ R) (n : ℕ)
    (hz : ‖z‖ ≤ C * (1 / 20 / s) ^ n) :
    ‖Y ^ n * z‖ ≤ C * (R * (1 / 20 / s)) ^ n := by
  rw [norm_mul, norm_pow]
  calc
    _ ≤ R ^ n * (C * (1 / 20 / s) ^ n) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg Y) hY n) hz (norm_nonneg z) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end NavierStokes.AxisJointAnalytic
