module
public import Euler.CylinderDirichletData
import Euler.MeanGradientTestSpace
public import Euler.TransverseEndpointCoordinates
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Euler.LpCylinderFullTime
import Euler.LpOperatorFieldAlgebra
import Euler.TransverseEndpointDifference
import Euler.TransverseEndpointEquation
import Euler.TransverseFixedClassical
import Euler.TransverseInitialInverse
public import Euler.TransverseSourceCoefficientPath
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Evaluation of the actual cylinder coefficients at a spatial label. -/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerVolterraConvolution
  EulerTransverseSourceCoefficientPath EulerTransverseEndpointCoordinates
open scoped BoundedContinuousFunction

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

def labelFrame (x : Space) : C(Icc (0 : ℝ) T,U →L[ℝ] E) := pathEvaluation x D.Q
def labelFrameDerivative (x : Space) : C(Icc (0 : ℝ) T,U →L[ℝ] E) := pathEvaluation x D.Q₁
def labelFrameSecond (x : Space) : C(Icc (0 : ℝ) T,U →L[ℝ] E) := pathEvaluation x D.Q₂
def labelHessian (x : Space) : C(Icc (0 : ℝ) T,E →L[ℝ] E) := pathEvaluation x D.H

omit [CompleteSpace U] [CompleteSpace E] in
theorem labelFrame_lower (x : Space) (t : Icc (0 : ℝ) T) (v : U) :
    D.lower*‖v‖^2 ≤ ‖D.labelFrame x t v‖^2 := D.lower_bound t x v

omit [CompleteSpace U] [CompleteSpace E] in
theorem labelFrame_derivative (x : Space) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.labelFrame x))
      (D.labelFrameDerivative x t) (Icc (0 : ℝ) T) t := by
  change HasDerivWithinAt (fun s => D.Q (projIcc 0 T D.time_pos.le s) x)
    (D.Q₁ t x) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem D.time_pos.le t.property] using D.derivative t t.property x

omit [CompleteSpace U] [CompleteSpace E] in
theorem labelFrame_second_derivative (x : Space) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.labelFrameDerivative x))
      (D.labelFrameSecond x t) (Icc (0 : ℝ) T) t := by
  change HasDerivWithinAt (fun s => D.Q₁ (projIcc 0 T D.time_pos.le s) x)
    (D.Q₂ t x) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem D.time_pos.le t.property] using D.second_derivative t t.property x

omit [CompleteSpace U] [CompleteSpace E] in
theorem labelFrame_equation (x : Space) (t : Icc (0 : ℝ) T) :
    D.labelFrameSecond x t = -((D.labelHessian x t).comp (D.labelFrame x t)) := by
  apply ContinuousLinearMap.ext
  intro v
  exact D.jacobi t x v

omit [CompleteSpace U] [CompleteSpace E] in
theorem labelHessian_upper (x : Space) (t : Icc (0 : ℝ) T) (v : E) :
    ⟪D.labelHessian x t v,v⟫_ℝ ≤ D.potential*‖v‖^2 := D.potential_bound t x v

/-- The already constructed finite-dimensional stationary history, at this
label, applied to an ordinary terminal coordinate. -/
def labelCoordinate (x : Space) : U →L[ℝ] C(Icc (0 : ℝ) T,U) :=
  continuousCoordinateVelocity T D.time_pos.le (D.labelFrame x) (D.labelFrameDerivative x)
    (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
    D.potential D.potential_nonneg (D.labelHessian_upper x) D.small

def labelVelocity (x : Space) : U →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  historyVelocity T D.time_pos.le (D.labelFrame x) (D.labelFrameDerivative x)
    (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
    D.potential D.potential_nonneg (D.labelHessian_upper x) D.small

theorem labelVelocity_apply (x : Space) (Y : U) (t : Icc (0 : ℝ) T) :
    D.labelVelocity x Y t = D.Q t x (D.labelCoordinate x Y t) := rfl

end EulerCylinderDirichlet.Coefficients
