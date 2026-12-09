module

public import Euler.GaussianHeatGenerator
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Real

@[expose] public section

/-! Differentiation of jointly continuous operator families without operator-norm differentiability. -/

noncomputable section

namespace EulerStrongOperatorDerivative

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A product rule requiring joint strong continuity only at the limiting derivative vector. -/
theorem hasDerivAt_apply (A : ℝ → E →L[ℝ] F) u t u' a'
    (hu : HasDerivAt u u' t) (ha : HasDerivAt (A · (u t)) a' t)
    (hc : ContinuousAt (fun p => A p.1 p.2) (t, u')) :
    HasDerivAt (fun s => A s (u s)) (A t u' + a') t := by
  apply hasDerivAt_iff_tendsto_slope.2
  exact ((hc.tendsto.comp ((show Tendsto (fun r => r) (𝓝[≠] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds hu.tendsto_slope) : Tendsto (fun s => A s (slope u t s)) (𝓝[≠] t) (𝓝 (A t u'))).add ha.tendsto_slope).congr'
    (Eventually.of_forall (fun s => ((fun A u (t s : ℝ) ↦ show slope (fun r => A r (u r)) t s = A s (slope u t s) + slope (A · (u t)) t s by
        simp [slope, vsub_eq_sub, map_smul, map_sub]
        rw [← smul_add]
        congr 1
        abel) A u t s).symm))

end EulerStrongOperatorDerivative

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedWeakDerivative EulerClosedTranslationGraph EulerStrongOperatorDerivative
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The real extension is the nonnegative-variance heat operator evaluated at the positive part. -/
theorem realLineHeat_eq_toNNReal a t f :
    realLineHeat period a t f = lineHeat period a t.toNNReal f := by
  rw [realLineHeat, lineHeat_eq_standardGaussian]
  rw [(show sqrt (t.toNNReal : ℝ) = sqrt t by simp only [sqrt, toNNReal_coe])]

/-- Real-parameter version of the actual bounded heat operator. -/
def realLineHeatOperator (a : LiftTangent) (t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period :=
  lineHeatOperator period a t.toNNReal

@[simp] theorem realLineHeatOperator_apply a t f :
    realLineHeatOperator period a t f = realLineHeat period a t f :=
  (realLineHeat_eq_toNNReal period a t f).symm

/-- Product rule for the real heat operator applied to a differentiable input curve. -/
theorem realLineHeat_varying_input a u t
    u' g h (ht : 0 < t) (hu : HasDerivAt u u' t)
    (hD : HasDerivAt (lineOrbit period a (u t)) g 0)
    (hDD : HasDerivAt (lineOrbit period a g) h 0) :
    HasDerivAt (fun s => realLineHeat period a s (u s))
      (realLineHeat period a t u' + (1/2 : ℝ) • realLineHeat period a t h) t := by
  simpa [realLineHeatOperator_apply] using (hasDerivAt_apply (realLineHeatOperator period a) u t u'
      ((1/2 : ℝ) • realLineHeat period a t h) hu
      (by simpa [realLineHeatOperator_apply] using realLineHeat_generator_pos period a (u t) g h hD hDD ht)
      (by simpa [realLineHeatOperator_apply] using ((show Continuous (fun p => realLineHeat period a p.1 p.2) by
          simp_rw [realLineHeat_eq_toNNReal]
          exact (lineHeat_joint_continuous period a).comp
            ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd))).continuousAt (x := (t,u'))))

end EulerGaussianCylinderHeat
