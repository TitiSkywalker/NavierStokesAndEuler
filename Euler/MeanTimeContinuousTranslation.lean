module
public import Euler.MeanTimeTranslation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
public import Euler.TimeH1ReconstructionNaturality
import Euler.OperatorGevreyCalculus
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Spatial translations of continuous ordinary-L² time paths

The actual H¹ reconstruction commutes with spatial translation. Therefore
regularity and bounds for its two Bochner fields imply uniform-in-time
spatial orbit regularity, and evaluation at each time loses no derivative
or additional constant.
-/

noncomputable section

namespace EulerMeanTimeContinuousTranslation

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerTimeLp EulerTimeH1Reconstruction EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2) := inferInstance

/-- Ordinary spatial translation of every time value of a continuous L² path. -/
def pathTranslation (T : ℝ) (a : Space) :
    C(Icc (0 : ℝ) T, L2) →L[ℝ] C(Icc (0 : ℝ) T, L2) :=
  (translation a).toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem pathTranslation_apply (T : ℝ) (a : Space)
    (p : C(Icc (0 : ℝ) T, L2)) (t : Icc (0 : ℝ) T) :
    pathTranslation T a p t = translation a (p t) := rfl

/-- Translation of the actual continuous reconstruction equals reconstruction
of the translated value and derivative fields. -/
theorem pathTranslation_reconstruction (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (p q : TimeLp T L2) :
    pathTranslation T a (reconstruction T hT (p,q)) =
      reconstruction T hT (timeTranslation T a p, timeTranslation T a q) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_timeLift T hT (translation a).toContinuousLinearMap p q t).symm

/-- Uniform-in-time spatial regularity follows from the actual two-field H¹ data. -/
theorem reconstruction_translation_contDiff (T : ℝ) (hT : 0 ≤ T)
    (p q : TimeLp T L2) {n : ℕ∞ω}
    (hp : ContDiff ℝ n (fun a : Space => timeTranslation T a p))
    (hq : ContDiff ℝ n (fun a : Space => timeTranslation T a q)) :
    ContDiff ℝ n (fun a : Space => pathTranslation T a (reconstruction T hT (p,q))) := by
  have heq : (fun a : Space => pathTranslation T a (reconstruction T hT (p,q))) =
      fun a : Space => reconstruction T hT (timeTranslation T a p, timeTranslation T a q) :=
    funext (fun a => pathTranslation_reconstruction T hT a p q)
  exact Eq.mpr (congrArg (fun g : Space → C(Icc (0 : ℝ) T, L2) => ContDiff ℝ n g) heq)
    (reconstruction_contDiff T hT (fun a : Space => timeTranslation T a p)
      (fun a : Space => timeTranslation T a q) hp hq)

/-- Every actual time value has a smooth ordinary spatial translation orbit. -/
theorem pathTranslation_evaluation_contDiff (T : ℝ)
    (p : C(Icc (0 : ℝ) T, L2)) {n : ℕ∞ω}
    (hp : ContDiff ℝ n (fun a : Space => pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ n (fun a : Space => translation a (p t)) := by
  change ContDiff ℝ n ((ContinuousMap.evalCLM ℝ t) ∘ (fun a : Space => pathTranslation T a p))
  exact ContDiff.comp (g := ContinuousMap.evalCLM ℝ t) (f := fun a : Space => pathTranslation T a p)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, L2)) (F := L2) (ContinuousMap.evalCLM ℝ t)) hp

end EulerMeanTimeContinuousTranslation
