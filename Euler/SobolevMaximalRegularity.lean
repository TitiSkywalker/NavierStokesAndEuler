module

public import Euler.MaximalTopCauchy
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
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
public import Init.Tactics
public import Euler.TimeLpMap
open Filter

@[expose] public section

/-! Genuine all-finite-order maximal regularity for actual viscous cylinder mild solutions. -/

noncomputable section

namespace EulerSobolevMaximalRegularity

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerTimeLp EulerVolterraConvolution EulerRegularizedTopBlocks EulerMaximalTopCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Completion supplies the genuine higher-order limit of the actual viscous approximations. -/
theorem exists_maximal_mild_limit {q} ν hν T hT
    u₀ (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    u
    (hsol : ∀ t,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    ∃ U,
      Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) atTop (𝓝 U) := (fun u hu ↦ (cauchySeq_tendsto_of_complete hu : ∃ U, Tendsto u atTop (𝓝 U))) (fun n => pathLp T hT (maximalApproximation period q T n u)) (maximalApproximation_cauchy period ν hν T hT u₀ f u hsol : CauchySeq (fun n => pathLp T hT (maximalApproximation period q T n u)))

/-- The actual higher-order limit restricts to the original viscous solution almost everywhere. -/
theorem maximal_limit_restriction {q} T hT
    u U
    (hU : Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) atTop (𝓝 U)) :
    ((fun t => restrictOperator period (by omega : q+1 ≤ 2+q) (U t)) =ᵐ[timeMeasure T] extendPath T hT u) :=
  limit_restriction_ae T hT (restrictOperator period (by omega : q+1 ≤ 2+q))
    (maximalApproximation period q T · u) u U hU (maximalApproximation_low_tendsto period q T u)

end EulerSobolevMaximalRegularity
