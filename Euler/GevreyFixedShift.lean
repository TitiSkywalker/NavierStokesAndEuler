module
public import Euler.EulerProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Order.Monotone.Odd
import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Absorbing a fixed factorial shift into a coefficient radius

The factor `(n+1)²` costs only `4^n`. Thus the one-shift estimate for an actual
bounded inverse becomes a shift-zero coefficient estimate at a larger fixed
radius. The enlargement is independent of the derivative order.
-/

namespace EulerGevrey

/-- The elementary exponential bound needed for one fixed derivative shift. -/
theorem succ_le_two_pow_real (n : ℕ) : (n : ℝ)+1 ≤ (2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      linarith [show (0 : ℝ) ≤ n by positivity]

/-- One fixed factorial shift is a fixed radius enlargement for coefficients. -/
theorem majorant_one_le_radius_four (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    majorant R 1 n ≤ R*majorant (4*R) 0 n := by
  have hs : ((n : ℝ)+1)^2 ≤ (4 : ℝ)^n := by
    have h := (sq_le_sq₀ (by positivity) (by positivity)).2 (succ_le_two_pow_real n)
    calc
      ((n : ℝ)+1)^2 ≤ ((2 : ℝ)^n)^2 := h
      _ = (4 : ℝ)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  calc
    majorant R 1 n = (R*(R^n*(n.factorial : ℝ)^2))*((n : ℝ)+1)^2 := by
      simp only [majorant, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ (R*(R^n*(n.factorial : ℝ)^2))*(4 : ℝ)^n :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = R*majorant (4*R) 0 n := by
      simp only [majorant, Nat.add_zero]
      ring

end EulerGevrey
