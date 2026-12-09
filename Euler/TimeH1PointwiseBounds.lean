module

public import Euler.TerminalTimePrimitive
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Quantitative pointwise bounds for genuine time-H¹ representatives

Absolute continuity and the actual Bochner L² derivative give exact integral
increments, square-root continuity, and initial/terminal trace bounds.
-/

noncomputable section

namespace EulerTimeH1PointwiseBounds

open MeasureTheory Set EulerTimeLp EulerTerminalTimePrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T) (g : TimeLp T E) (η : ℝ → E)
  (hη : AbsolutelyContinuousOnInterval η 0 T)
  (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (g t) t)

include hT hη hder in
/-- The terminal primitive plus the actual terminal value reconstructs any H¹ representative. -/
theorem eq_primitive_add_terminal t (ht : t ∈ Icc (0 : ℝ) T) :
    η t = realPrimitive T g t + η T := sub_eq_iff_eq_add.1 (eq_realPrimitive_of_ac_hasDerivAt_ae T hT g (fun r => η r-η T)
      (hη.sub ((LipschitzWith.const (η T)).lipschitzOnWith.absolutelyContinuousOnInterval) : AbsolutelyContinuousOnInterval (fun r => η r-η T) 0 T) (show ∀ᵐ r ∂timeMeasure T, HasDerivAt (fun s => η s-η T) (g r) r by
          filter_upwards [hder] with r hr
          exact hr.sub_const (η T)) (sub_self _) t ht)

end EulerTimeH1PointwiseBounds
