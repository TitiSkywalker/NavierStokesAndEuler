module

public import Euler.GevreyDifferentiatedEquation
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact restriction compatibility of actual finite Gevrey energies and derivative losses. -/

noncomputable section

namespace EulerGevreyRestriction

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerH6Pressure EulerSobolevGevreyOperators EulerSobolevWordLevel EulerGevreyMetricComparison
  EulerGevreyDifferentiatedEquation EulerBaseWordMetric EulerGevreyBaseTransport EulerSobolevTransportCommutator

variable (period : ℝ) [Fact (0 < period)]

/-- Actual derivative words agree after restricting the input to any sufficiently high Sobolev level. -/
theorem wordAtLevel_restrict {p q r n} hqp w (hq : n+r ≤ q)
    (u : SobolevSpace period p) :
    wordAtLevel period r n w hq (restrictOperator period hqp u) = wordAtLevel period r n w (hq.trans hqp) u := by aesop

/-- Every literal metric-energy derivative is unchanged by a valid Sobolev restriction. -/
theorem energyValues_restrict {p q} hqp r N (hN : N+r ≤ q)
    (u : SobolevSpace period p) :
    energyValues period r N hN (restrictOperator period hqp u) = energyValues period r N (hN.trans hqp) u := by
  funext I a
  simp only [← energyWordOperator_apply]
  change value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega)
    (wordAtLevel period r I.1.val I.2 (by have := I.1.isLt; omega) (restrictOperator period hqp u))) = _
  exact congrArg (fun x => value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega) x))
    (wordAtLevel_restrict period hqp I.2 (by have := I.1.isLt; omega) u)

/-- The complete-solution truncation leaves every retained actual Gevrey norm unchanged. -/
theorem weightedNorm_truncate {s} r N (hN : N+r ≤ s) ρ
    u :
    weightedNorm period r N ρ (truncateOperator period s u) = weightedNorm period r N ρ u := (fun {p q : ℕ} (hqp : q ≤ p) (r N : ℕ) (hN : N+r ≤ q) (ρ : ℝ)
      (u : SobolevSpace period p) ↦ show weightedNorm period r N ρ (restrictOperator period hqp u) = weightedNorm period r N ρ u by
      apply Finset.sum_congr rfl
      intro n hn
      apply congrArg (fun x : ℝ => EulerPacketWeights.weight ρ n*x)
      exact blockNorm_unique period (toJet period (restrictOperator period hqp u)) (toJet period u) rfl
        (by have := Finset.mem_range.1 hn; omega) (by have := Finset.mem_range.1 hn; omega)) (by omega : s ≤ s+1) r N hN ρ u

end EulerGevreyRestriction
