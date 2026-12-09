module

public import Euler.RegularizedWordEquation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude

@[expose] public section

/-! The actual energy-order regularized words converge uniformly in time and preserve pressure closedness. -/

noncomputable section

namespace EulerRegularizedWordEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerMildWordEquation EulerMildTopWord EulerHeatRegularizedPaths EulerVolterraConvolution
  EulerSobolevWordConstraints EulerDivergenceFreeHeat EulerGaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The unregularized energy-order word retained as an actual H⁰ time path. -/
def energyWordPath {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period 0) :=
  mapPath period T (boundedWordBlock period 0 m (by omega : 0+m ≤ q+1) w) u

/-- Every actual energy-order word of the regularized mild solution converges uniformly in L² time paths, including the top order. -/
theorem regularizedWordPath_value_tendsto {q m} hm (w : Fin m → Fin 4)
    T (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    Filter.Tendsto (fun n => (valueOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedWordPath period hm n w T u)) Filter.atTop
      (𝓝 ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T) (energyWordPath period hm w T u))) := by
  let v := energyWordPath period hm w T u
  have h := (pathHeat_continuous period T v).continuousAt.tendsto.comp regularizerVariance_tendsto
  rw [(show pathHeat period 0 T 0 v = v by
      apply ContinuousMap.ext
      intro t
      exact heatOperator_zero period (v t))] at h
  simpa [(fun {q m : ℕ} hm n w
      T u ↦ show (valueOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) (regularizedWordPath period hm n w T u) =
        (valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
          (pathHeat period 0 T (regularizerVariance n) (energyWordPath period hm w T u)) by
      apply ContinuousMap.ext
      intro t
      change value period (regularizedWordBlock period hm n w (truncateOperator period q (u t))) =
        value period (heatOperator period 0 (regularizerVariance n) (boundedWordBlock period 0 m (by omega) w (u t)))
      simp only [regularizedWordBlock_value, heatOperator_value, boundedWordBlock_value]), Function.comp_def] using (((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.continuousAt.tendsto.comp h)

/-- Every regularized pressure word stays in the actual lifted gradient space, without assuming an unregularized derivative of that order. -/
theorem regularizedWordBlock_gradient {q m} hm n (w : Fin m → Fin 4)
    κ m₀ (p : SobolevSpace period q)
    (hp : value period p ∈ gradientSpace period κ m₀) :
    value period (regularizedWordBlock period hm n w p) ∈ gradientSpace period κ m₀ := by
  change value period (boundedWordBlock period 2 m (by omega) w (heatRegularizer period q n p)) ∈ _
  rw [boundedWordBlock_value]
  apply word_gradient period (by omega : m ≤ q+3) κ m₀ (heatRegularizer period q n p) _ w
  rw [heatRegularizer_value]
  exact (fun κ m v p
      (hp : p ∈ gradientSpace period κ m) ↦ show cylinderHeat period v p ∈ gradientSpace period κ m by
      apply (gradientSpace period κ m).starProjection_eq_self_iff.1
      change gradientProjection period κ m (cylinderHeat period v p) = cylinderHeat period v p
      rw [gradientProjection_cylinderHeat]
      have hA : gradientProjection period κ m p = p := (gradientSpace period κ m).starProjection_eq_self_iff.2 hp
      rw [hA]) κ m₀ (regularizerVariance n) (value period p) hp

end EulerRegularizedWordEquation
