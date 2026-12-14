module
public import Euler.MeanFrameCoefficients
import Mathlib.Analysis.ODE.PicardLindelof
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
public import Euler.TimeH1FrameTransport
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# A fixed Hilbert derivative space for the actual mean inverse

The fixed space is `TimeLp T solenoidalSpace`: the terminal condition is built
into its primitive and the initial value is free. Forward transport differentiates
F times that primitive; backward transport uses the constructed Gram left inverse.
These maps are proved inverse, so no parameter-dependent test space is hidden
when comparing translated or differentiated coefficients.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open Set InnerProductSpace ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerMeanSolenoidal EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerTimeH1FrameTransport EulerTransverseGramPath EulerTransverseCoordinateRegularity
  EulerTransverseStrongEstimates

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)

/-- Actual bounded derivative transport back to the fixed solenoidal Hilbert space. -/
def meanBackward : meanDerivatives T hT FInv →L[ℝ] TimeLp T solenoidalSpace :=
  (productDerivative T hT
    (frameLeftInversePath T (solenoidalFrame T F) (meanFrameCoercivity T FInv)
      (meanFrameCoercivity_pos T FInv) (solenoidalFrame_lower T FInv F hInv))
    (frameLeftInverseDerivativePath T (solenoidalFrame T F) (solenoidalFrame T F₁)
      (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
      (solenoidalFrame_lower T FInv F hInv))).comp (meanDerivatives T hT FInv).subtypeL

variable (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)

/-- Forward then backward transport recovers every fixed derivative field. -/
theorem meanBackward_forward (v : TimeLp T solenoidalSpace) :
    meanBackward T hT FInv F F₁ hInv (meanTestMap T hT FInv F F₁ hF hInv v) = v :=
  coordinateDerivative_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) v

/-- Backward then forward transport recovers every admissible mean derivative. -/
theorem meanForward_backward
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (u : meanDerivatives T hT FInv) :
    meanTestMap T hT FInv F F₁ hF hInv (meanBackward T hT FInv F F₁ hInv u) = u := by
  apply Subtype.ext
  exact coordinateDerivative_reconstruct_of_range T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF)
    (u : TimeLp T L2) (meanPrimitive_in_frame_range T hT FInv F hRight u)

/-- Explicit polynomial transport cost for the mean fixed-space formulation. -/
def meanTransportCost : ℝ :=
  transportCost T (solenoidalFrame T F) (solenoidalFrame T F₁) (meanFrameCoercivity T FInv)

include hT in
/-- The actual transport cost is positive. -/
theorem meanTransportCost_pos : 0 < meanTransportCost T FInv F F₁ :=
  transportCost_pos T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)

/-- The forward transport retains a quantitative lower kinetic bound. -/
theorem meanForward_norm_sq_lower (v : TimeLp T solenoidalSpace) :
    (meanTransportCost T FInv F F₁)⁻¹^2*‖v‖^2 ≤
      ‖meanTestMap T hT FInv F F₁ hF hInv v‖^2 :=
  productDerivative_norm_sq_lower T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) v

end EulerMeanVariationalInverse
