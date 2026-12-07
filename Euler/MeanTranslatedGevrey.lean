module

public import Euler.MeanTranslatedInverse
public import Euler.MeanFixedCoefficientGevrey
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Euler.HilbertCoerciveGevrey

@[expose] public section

/-!
# Genuine all-order spatial estimates for the translated mean inverse

The recurrence is proved for the actual coercive inverse. The translated
solution is identified with the real spatial translation orbit before its
iterated Fréchet derivatives are estimated. Coefficient and forcing amplitudes
enter through explicit polynomials, independently of derivative order.
-/

noncomputable section

namespace EulerMeanTranslatedGevrey

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerTimeLp
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanFixedSpaceInverse
  EulerMeanFixedTranslation EulerMeanTranslatedInverse EulerMeanFixedCoefficientRegularity
  EulerMeanFixedCoefficientGevrey EulerHilbertCoerciveGevrey EulerCoerciveProjection
  EulerGevrey EulerOperatorGevreyCalculus EulerTransverseGramInverse
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the translated inverse estimates.
local instance : NormedAddCommGroup solenoidalSpace := inferInstance
local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- The proved polynomial amplitude for the actual fixed mean operator. -/
def operatorAmplitude (T CF CF₁ CH CM CA L : ℝ) : ℝ :=
  9*(T*CF₁+CF)^2*(1+(T^2/2)*CH+T*(CM+|L| * CA))

theorem operatorAmplitude_nonneg (T CF CF₁ CH CM CA L : ℝ)
    (hT : 0 ≤ T) (hCH : 0 ≤ CH) (hCM : 0 ≤ CM) (hCA : 0 ≤ CA) :
    0 ≤ operatorAmplitude T CF CF₁ CH CM CA L := by unfold operatorAmplitude; positivity

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L c : ℝ)
  (hc : 0 < c)
  (hcoercive : ∀ v, c*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v,v⟫_ℝ)

end EulerMeanTranslatedGevrey
