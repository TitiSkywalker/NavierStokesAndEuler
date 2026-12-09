module

public import Euler.MeanBoundaryTranslation
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact spatial difference-quotient commutators with the actual mixed boundary operator. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest
  EulerMeanCutoffCurl
open scoped ENNReal

theorem lpNorm_translated {E} [NormedAddCommGroup E]
    (f : Space → E) (hf : Continuous f) a p :
    lpNorm (fun x => f (x+a)) p volume = lpNorm f p volume := by
  have hm := measurePreserving_add_right (volume : Measure Space) a
  have hfc : AEStronglyMeasurable (fun x => f (x+a)) volume := by apply (hf.aestronglyMeasurable.comp_measurePreserving hm)
  rw [← toReal_eLpNorm hfc, ← toReal_eLpNorm hf.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm)

theorem cutoffBound_translate χ a :
    cutoffBound (χ.translate a) = cutoffBound χ := by
  unfold cutoffBound
  rw [(funext fun x => gradient_translated a χ.field x : gradient (χ.translate a).field = fun x => gradient χ.field (x+a))]
  change 3 * cutoffCurlConstant *
    (lpNorm (fun x => χ.field (x+a)) ∞ volume + lpNorm (fun x => gradient χ.field (x+a)) 3 volume) = _
  rw [lpNorm_translated χ.field χ.smooth.continuous,
    lpNorm_translated (gradient χ.field) (contDiff_gradient χ.smooth).continuous]

def Cutoff.differenceQuotient (χ : Cutoff) (a : Space) (h : ℝ) : Cutoff :=
  ((χ.translate (h • a)).sub χ).scale h⁻¹

theorem Cutoff.differenceQuotient_field (χ : Cutoff) a h x :
    (χ.differenceQuotient a h).field x = h⁻¹ * (χ.field (x + h • a) - χ.field x) := rfl

end EulerMeanBoundary
