module

public import Euler.MildEquationBridge
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

/-! Equivalence between genuine gained-derivative and ordinary heat-Duhamel solution formulas. -/

noncomputable section

namespace EulerGainedMildFormula

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerVolterraConvolution EulerDuhamelDifferentiation EulerMildEquationBridge
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine heat-plus-gained-Duhamel construction as an actual continuous Sobolev path. -/
def mildPath (q : ℕ) (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period (q+1)) :=
  freeHeatPath period (q+1) ν T u₀ +
    convolution T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
      (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
      (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
      (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f

/-- The actual gained mild path has the original singular-kernel integral formula. -/
theorem mildPath_apply q ν hν T hT
    u₀ f
    t :
    mildPath period q ν hν T hT u₀ f t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)) := by
  change heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+_ = _
  simp only [convolution_eq_interval T hT (heatKernel period q ν hν) (parabolicKernelBound ν) (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT) (fun r hr => parabolicKernelBound_nonneg ν r hr.1) (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t]

/-- The lower Sobolev restriction of the genuine gained path is precisely ordinary Duhamel evolution. -/
theorem mildPath_truncate q ν hν T hT
    u₀ f
    t :
    truncateOperator period q (mildPath period q ν hν T hT u₀ f t) =
      heatFlow period q ν t.val (truncateOperator period q u₀)+duhamel period ν T hT f t.val := by
  change truncateOperator period q (heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+_) = _
  simp only [map_add, truncate_heatOperator, truncate_heatConvolution]
  rfl

/-- The actual complete high-order path satisfies the singular mild formula exactly when its restriction satisfies ordinary Duhamel. -/
theorem gained_mild_iff q ν hν T hT
    u₀ (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    (∀ t, u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) ↔
    (∀ t, truncateOperator period q (u t) =
      heatFlow period q ν t.val (truncateOperator period q u₀)+duhamel period ν T hT f t.val) := by
  constructor <;> intro h t
  · exact (congrArg (truncateOperator period q) ((h t).trans (mildPath_apply period q ν hν T hT u₀ f t).symm : u t = mildPath period q ν hν T hT u₀ f t)).trans (mildPath_truncate period q ν hν T hT u₀ f t)
  · exact ((show Function.Injective (truncateOperator period q) by
            intro u v h
            apply value_injective period
            exact congrArg (value period (q := q)) h) ((h t).trans (mildPath_truncate period q ν hν T hT u₀ f t).symm) : u t = mildPath period q ν hν T hT u₀ f t).trans (mildPath_apply period q ν hν T hT u₀ f t)

end EulerGainedMildFormula
