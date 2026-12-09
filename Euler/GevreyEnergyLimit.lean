module

public import Euler.MetricPathConvergence
public import Euler.GevreyMetricEstimate
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Euler.GevreyRestriction

@[expose] public section

/-! The actual finite Gevrey metric energy passes to strong Sobolev limits. -/

noncomputable section

namespace EulerGevreyEnergyLimit

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGevreyMetricComparison
  EulerGevreyDifferentiatedEquation EulerGevreyMetricEstimate EulerGevreyRestriction
  EulerMetricPathConvergence EulerWeightedCylinderEnergy EulerFiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine strong lower-order limit retains every finite metric-energy bound whose derivative cutoff is retained. -/
theorem energyNorm_limit_bound {p q} hqp N hN ρ
    K (u : ℕ → SobolevSpace period p) (e : SobolevSpace period q)
    (h : Filter.Tendsto (fun n => restrictOperator period hqp (u n)) Filter.atTop (𝓝 e))
    M (hb : ∀ n, energyNorm period N (hN.trans hqp) ρ K (u n) ≤ M) :
    energyNorm period N hN ρ K e ≤ M := by
  apply le_of_tendsto (((fun {s : ℕ} N (hN : N+6 ≤ s) ρ
      K ↦ show Continuous (energyNorm period N hN ρ K) by
      unfold energyNorm weightedMetricSum
      apply continuous_finsetSum
      intro I _
      apply Continuous.const_mul
      exact familyMetricNorm_continuous.comp
        (continuous_const.prodMk ((continuous_apply I).comp ((fun {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) ↦ show Continuous (energyValues period q N hN) by
            apply continuous_pi
            intro I
            apply continuous_pi
            intro a
            exact (energyWordOperator period q N hN I a).continuous.congr
              (energyWordOperator_apply period q N hN I a ·)) 6 N hN)))) N hN ρ K).continuousAt.tendsto.comp h)
  exact Filter.Eventually.of_forall (fun n => by
    change energyNorm period N hN ρ K (restrictOperator period hqp (u n)) ≤ M
    rw [(fun {p q : ℕ} hqp N (hN : N+6 ≤ q) ρ
      K (u : SobolevSpace period p) ↦ show energyNorm period N hN ρ K (restrictOperator period hqp u) =
        energyNorm period N (hN.trans hqp) ρ K u by
        unfold energyNorm
        rw [energyValues_restrict])]
    exact hb n)

end EulerGevreyEnergyLimit
