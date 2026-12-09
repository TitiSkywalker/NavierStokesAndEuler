module

public import Euler.CylinderSobolevDensity
public import Euler.SobolevHeat
public import Euler.SobolevRestriction
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
open Filter

@[expose] public section

/-! Smooth high-regularity approximations converging contractively in the original Sobolev order. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerCylinderSobolev EulerCylinderMollifier
  EulerMollifierRepresentative EulerSobolevHeat EulerGaussianCylinderHeat EulerNoncompactTransport
open scoped Topology ContDiff NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Three successive genuine heat smoothing steps. -/
def heatGainThree (q : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q+3) :=
  (heatGain period (q+2) v hv).comp ((heatGain period (q+1) v hv).comp (heatGain period q v hv))

/-- Its underlying field is exactly heat evolution with three times the variance. -/
theorem heatGainThree_value {q} v hv u :
    value period (heatGainThree period q v hv u) = cylinderHeat period (v+(v+v)) (value period u) := by simp [heatGainThree, ContinuousLinearMap.comp_apply, heatGain_value, cylinderHeat_semigroup]

/-- Forgetting the three gained derivatives recovers the usual contractive heat operator. -/
theorem restrict_heatGainThree {q} v hv u :
    restrictOperator period (by omega : q ≤ q+3) (heatGainThree period q v hv u) = heatOperator period q (v+(v+v)) u := by
  apply value_injective period
  simp only [value_restrictOperator, heatGainThree_value, heatOperator_value]

/-- A positive Gaussian scale tending to zero. -/
def smoothingVariance (n : ℕ) : ℝ≥0 := (cutoffScale n).toNNReal

theorem smoothingVariance_pos n : 0 < smoothingVariance n := Real.toNNReal_pos.2 (cutoffScale_pos n)

theorem smoothingVariance_tendsto : Tendsto smoothingVariance atTop (𝓝 0) := by
  change Tendsto (fun n => (cutoffScale n).toNNReal) atTop (𝓝 (0 : ℝ≥0))
  simpa [Real.toNNReal_zero, Function.comp_def, smoothingVariance] using (continuous_real_toNNReal.continuousAt.tendsto.comp cutoffScale_tendsto)

/-- An approximation having three extra strong derivatives and an actual C∞ representative. -/
def smoothApprox (q n : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period (q+3) :=
  (sobolevMollifier period (q+3) n).comp
    (heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n))

/-- Exact description of the approximation in its original Sobolev topology. -/
theorem restrict_smoothApprox {q} n u :
    restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u) =
      sobolevMollifier period q n (heatOperator period q
        (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) := by
  apply value_injective period
  change mollify period n (value period (heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n) u)) = _
  simp only [heatGainThree_value]
  rfl

/-- The approximations are contractive at the original Sobolev order. -/
theorem smoothApprox_bound {q} n u :
    ‖restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)‖ ≤ ‖u‖ := by
  simp only [restrict_smoothApprox]
  exact (sobolevMollifier_bound period n _).trans (heatOperator_bound period _ u)

/-- The smooth high-regularity approximations converge in the complete original Sobolev norm. -/
theorem smoothApprox_tendsto {q} u :
    Tendsto (fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u))
      atTop (𝓝 u) := by
  have hh := (heatOperator_continuous period u).continuousAt.tendsto.comp (show Tendsto (fun n => smoothingVariance n+(smoothingVariance n+smoothingVariance n))
      atTop (𝓝 0) by simpa [add_zero] using smoothingVariance_tendsto.add (smoothingVariance_tendsto.add smoothingVariance_tendsto))
  rw [heatOperator_zero] at hh
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun n => dist_nonneg) (fun n => (fun {q : ℕ} n u ↦ show dist (restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)) u ≤
        dist (heatOperator period q (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u +
          dist (sobolevMollifier period q n u) u by
      simp only [restrict_smoothApprox]
      exact (fun {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
          (M : X →L[ℝ] X) (hM : ∀ z, ‖M z‖ ≤ ‖z‖) (H u : X) ↦ show dist (M H) u ≤ dist H u + dist (M u) u by
          exact (dist_triangle (M H) (M u) u).trans (add_le_add (show dist (M H) (M u) ≤ dist H u by simpa [map_sub, ← dist_eq_norm] using hM (H-u)) (le_refl (dist (M u) u)))) (sobolevMollifier period q n) (sobolevMollifier_bound period n)
        (heatOperator period q (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u) n u)
  have hc : Tendsto (fun _n : ℕ => u) atTop (𝓝 u) := tendsto_const_nhds
  simpa [add_zero] using (show Tendsto (fun n => dist (heatOperator period q
      (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u) atTop (𝓝 0) by simpa [Function.comp_apply, dist_self] using hh.dist hc).add (show Tendsto (fun n => dist (sobolevMollifier period q n u) u) atTop (𝓝 0) by simpa [dist_self] using (sobolevMollifier_tendsto period u).dist hc)

/-- Each high-regularity approximation has a concrete smooth cylinder representative. -/
theorem smoothApprox_representative {q} n u :
    ∃ f,
      (value period (smoothApprox period q n u) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x) := by
  let U := heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n) u
  exact ⟨smoothMollifier period n (value period U), sobolevMollifier_representative period n U,
    smoothMollifier_smooth period n (value period U)⟩

end EulerCylinderSobolevSpace
