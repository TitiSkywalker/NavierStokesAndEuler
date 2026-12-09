module

public import Euler.TopBlockCauchy
public import Euler.RegularizedTopBlocks
public import Euler.HeatMaximalRegularity
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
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
public import Init.Tactics

@[expose] public section

/-! Actual maximal regularity at arbitrary finite Sobolev order via finitely many top derivative equations. -/

noncomputable section

namespace EulerMaximalTopCauchy

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerTimeLp EulerVolterraConvolution EulerMildWordEquation EulerMildTopWord
  EulerRegularizedMildEquation EulerRegularizedTopBlocks EulerHeatMaximalRegularity
  EulerTopBlockTimeNorm EulerSobolevTopBlocks EulerSobolevWordBlocks EulerHeatMaximalCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine full H^(q+2) heat regularizations form a strong Bochner Cauchy sequence, with no assumed derivative bound. -/
theorem maximalApproximation_cauchy {q} ν hν T hT
    u₀ (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    u
    (hsol : ∀ t,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    CauchySeq (fun n => pathLp T hT (maximalApproximation period q T n u)) := by
  apply cauchy_pathLp_of_blocks (restrictOperator period (by omega : q+1 ≤ 2+q))
    (fun w => wordBlock period 2 q w) ((fun q u ↦ show ‖u‖^2 ≤ ‖restrictOperator period (by omega : q+1 ≤ 2+q) u‖^2 +
        ∑ w, ‖wordBlock period 2 q w u‖^2 by
        have h := top_blocks_norm_sq period q u
        have hr := restrictOperator_bound period (by omega : 1+q ≤ q+1)
          (restrictOperator period (by omega : q+1 ≤ 2+q) u)
        simp only [restrictOperator_comp] at hr
        nlinarith [norm_nonneg (restrictOperator period (by omega : 1+q ≤ 2+q) u),
          norm_nonneg (restrictOperator period (by omega : q+1 ≤ 2+q) u)]) q)
    T hT (maximalApproximation period q T · u)
  · exact (pathLp_tendsto T hT _ u (maximalApproximation_low_tendsto period q T u)).cauchySeq
  · exact (fun {q : ℕ} ν hν T hT
          u₀ f
          u
          (hsol : ∀ t : Icc (0 : ℝ) T,
            u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
              ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)))
          w ↦ show CauchySeq (fun n => pathLp T hT ((wordBlock period 2 q w).compLeftContinuous ℝ (Icc (0 : ℝ) T)
            (maximalApproximation period q T n u))) by
          simpa only [maximalApproximation_word, higherTime] using (regularized_mild_cauchy period T hT ν hν
              (boundedWordBlock period 1 q (by omega) w u₀)
              (mapPath period T (boundedWordBlock period 0 q (by omega) w) f)
              (mapPath period T (boundedWordBlock period 1 q (by omega) w) u)
              (top_word_mild period ν hν T hT u₀ f u hsol w))) ν hν T hT u₀ f u hsol

end EulerMaximalTopCauchy
