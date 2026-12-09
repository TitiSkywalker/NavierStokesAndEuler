module

public import Euler.MeanTimeTranslation
public import Euler.TimeH1ReconstructionNaturality
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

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

local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2) := inferInstance

/-- Ordinary spatial translation of every time value of a continuous L² path. -/
def pathTranslation (T : ℝ) (a : Space) :
    C(Icc (0 : ℝ) T, L2) →L[ℝ] C(Icc (0 : ℝ) T, L2) :=
  (translation a).toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem pathTranslation_apply T a
    p t :
    pathTranslation T a p t = translation a (p t) := rfl

/-- Uniform-in-time spatial regularity follows from the actual two-field H¹ data. -/
theorem reconstruction_translation_contDiff T hT
    p q {n}
    (hp : ContDiff ℝ n (fun a => timeTranslation T a p))
    (hq : ContDiff ℝ n (fun a => timeTranslation T a q)) :
    ContDiff ℝ n (fun a => pathTranslation T a (reconstruction T hT (p,q))) := Eq.mpr (congrArg (fun g : Space → C(Icc (0 : ℝ) T, L2) => ContDiff ℝ n g) (funext (fun a => (fun (T : ℝ) (hT : 0 ≤ T) (a : Space)
      (p q : TimeLp T L2) ↦ show pathTranslation T a (reconstruction T hT (p,q)) =
        reconstruction T hT (timeTranslation T a p, timeTranslation T a q) by
        apply ContinuousMap.ext
        intro t
        apply (reconstruction_timeLift T hT (translation a).toContinuousLinearMap p q t).symm) T hT a p q) : (fun a : Space => pathTranslation T a (reconstruction T hT (p,q))) =
      fun a : Space => reconstruction T hT (timeTranslation T a p, timeTranslation T a q)))
    (reconstruction_contDiff T hT (fun a : Space => timeTranslation T a p)
      (fun a : Space => timeTranslation T a q) hp hq)

/-- Every actual time value has a smooth ordinary spatial translation orbit. -/
theorem pathTranslation_evaluation_contDiff T
    p {n}
    (hp : ContDiff ℝ n (fun a => pathTranslation T a p)) t :
    ContDiff ℝ n (fun a => translation a (p t)) := by
  change ContDiff ℝ n ((ContinuousMap.evalCLM ℝ t) ∘ (fun a => pathTranslation T a p))
  exact ContDiff.comp (g := ContinuousMap.evalCLM ℝ t) (f := fun a => pathTranslation T a p)
    (contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, L2)) (F := L2) (ContinuousMap.evalCLM ℝ t)) hp

end EulerMeanTimeContinuousTranslation
