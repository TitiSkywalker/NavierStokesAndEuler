module
public import Euler.EulerProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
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

/-! Exact coefficient functionals for the lifted Euler transport vector (κz,m·z). -/

noncomputable section

namespace EulerSobolevTransport

open InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport EulerVectorCylinder
  EulerCylinderSobolev EulerTransportDerivatives

/-- Coordinate functionals of the actual lifted transport vector, with the angle coordinate first. -/
def velocityComponents (κ : ℝ) (m : Vector3) : Fin 4 → Vector3 →L[ℝ] ℝ :=
  Fin.cons (innerSL ℝ m) (fun i : Fin 3 => κ • coordinate 3 i)

/-- The scale-normalized lifted velocity coefficients have norm at most one. -/
theorem velocityComponents_norm (κ : ℝ) (m : Vector3) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1) :
    ∀ i, ‖velocityComponents κ m i‖ ≤ 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [velocityComponents, Fin.cons_zero, innerSL_apply_norm] using hm
  · simp only [velocityComponents, Fin.cons_succ, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hκ (coordinate_norm_le 3 j) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

/-- These functionals recover exactly the four-dimensional transport direction. -/
theorem velocityComponents_direction (κ : ℝ) (m z : Vector3) :
    ∑ i : Fin 4, velocityComponents κ m i z • standardDirection i = transportDirection κ m z := by
  rw [Fin.sum_univ_succ]
  simp only [velocityComponents, Fin.cons_zero, Fin.cons_succ, innerSL_apply_apply,
    smul_apply]
  have hz : ∑ i : Fin 3, z i • EuclideanSpace.single i 1 = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  apply Prod.ext
  · change (⟪m,z⟫_ℝ • standardDirection 0 + ∑ i : Fin 3, (κ * z i) • standardDirection i.succ).1 = κ • z
    simp only [standardDirection_zero, standardDirection_succ, Prod.fst_add, Prod.fst_sum]
    change ⟪m,z⟫_ℝ • (0 : Vector3) + (∑ i : Fin 3, (κ*z i) • EuclideanSpace.single i 1) = κ • z
    rw [smul_zero, zero_add]
    calc
      (∑ i : Fin 3, (κ*z i) • EuclideanSpace.single i 1) = κ • ∑ i : Fin 3, z i • EuclideanSpace.single i 1 := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_smul κ (z i) _
      _ = κ • z := by rw [hz]
  · change (⟪m,z⟫_ℝ • standardDirection 0 + ∑ i : Fin 3, (κ * z i) • standardDirection i.succ).2 = ⟪m,z⟫_ℝ
    rw [Prod.snd_add, Prod.snd_sum]
    simp only [standardDirection_zero, standardDirection_succ, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero]

end EulerSobolevTransport
