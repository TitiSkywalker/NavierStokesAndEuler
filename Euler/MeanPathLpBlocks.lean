module

public import Euler.MeanTimeContinuousTranslation
public import Euler.ParameterSobolevLinear
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Euler.TimeLpLinearity
open Real

@[expose] public section

/-! Uniform-time spatial word bounds imply the genuine Bochner word bounds. -/

noncomputable section

namespace EulerMeanTimeContinuousTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerTimeLp EulerParameterWordGevrey
open scoped ContDiff

theorem pathLpOperator_norm_sqrt {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    T hT : ‖pathLpOperator (E := E) T hT‖ ≤ sqrt T := by
  apply opNorm_le_bound _ (sqrt_nonneg T)
  intro f
  simpa only [pathLpOperator_apply, (show (measureUnivNNReal (timeMeasure T) : ℝ) = T by
      change (timeMeasure T univ).toReal = T
      simp only [timeMeasure, Measure.restrict_apply_univ, volume_Icc,
        sub_zero, ENNReal.toReal_ofReal hT]), ← sqrt_eq_rpow] using pathLp_bound T hT f

/-- The genuine Bochner embedding commutes with all external spatial words. -/
theorem pathLp_block_le {ι} [Fintype ι] (directions : ι → Space) q
    T hT p
    (hp : ContDiff ℝ ∞ (fun a => pathTranslation T a p)) n x :
    block directions q (fun a => timeTranslation T a (pathLp T hT p)) n x ≤
      sqrt T*block directions q (fun a => pathTranslation T a p) n x := (congrArg (fun f => block directions q f n x) (funext (fun a => (fun (T : ℝ) (hT : 0 ≤ T) (a : Space)
      (p : C(Icc (0 : ℝ) T,L2)) ↦ (pathLp_map T hT (translation a).toContinuousLinearMap p : timeTranslation T a (pathLp T hT p) = pathLp T hT (pathTranslation T a p))) T hT a p) : (fun a : Space => timeTranslation T a (pathLp T hT p)) =
      (pathLpOperator T hT) ∘ (fun a : Space => pathTranslation T a p))).trans_le
    ((block_comp_clm_le
        (E := C(Icc (0 : ℝ) T,L2)) (F := TimeLp T L2)
        directions q (pathLpOperator (E := L2) T hT)
        (fun a : Space => pathTranslation T a p) hp n x).trans (mul_le_mul_of_nonneg_right (pathLpOperator_norm_sqrt T hT : ‖pathLpOperator (E := L2) T hT‖ ≤ Real.sqrt T) (block_nonneg directions q _ n x)))

end EulerMeanTimeContinuousTranslation
