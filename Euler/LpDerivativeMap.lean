module
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Homotopy.Basic
import Batteries.Data.MLList.Basic
import Batteries.Lean.Expr
import Mathlib.Analysis.BoxIntegral.Partition.Split
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.Analysis.Real.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Monotone.Odd
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Echelon.Core
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.PartitionOfUnity
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.NumberTheory.Zsqrtd.Basic
import Std.Time.Date.Unit.Week
import Std.Time.Date.Unit.Year
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Currying an actual L² field of derivatives into a bounded derivative operator. -/

noncomputable section

namespace EulerLpDerivative

open MeasureTheory

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X)

def applyDerivative (D : Lp (P →L[ℝ] V) 2 μ) (a : P) : Lp V 2 μ :=
  (ContinuousLinearMap.apply ℝ V a).compLpL 2 μ D

theorem applyDerivative_ae (D : Lp (P →L[ℝ] V) 2 μ) (a : P) :
    applyDerivative μ D a =ᵐ[μ] fun x => D x a :=
  (ContinuousLinearMap.apply ℝ V a).coeFn_compLp D

theorem applyDerivative_norm_le (D : Lp (P →L[ℝ] V) 2 μ) (a : P) :
    ‖applyDerivative μ D a‖ ≤ ‖D‖ * ‖a‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [applyDerivative_ae μ D a] with x hx
  rw [hx, mul_comm]
  exact (D x).le_opNorm a

def derivativeLinear (D : Lp (P →L[ℝ] V) 2 μ) : P →ₗ[ℝ] Lp V 2 μ where
  toFun := applyDerivative μ D
  map_add' a b := by
    apply Lp.ext
    filter_upwards [applyDerivative_ae μ D (a+b), applyDerivative_ae μ D a,
      applyDerivative_ae μ D b, Lp.coeFn_add (applyDerivative μ D a) (applyDerivative μ D b)]
      with x hab ha hb hs
    rw [hab, hs]
    simp only [Pi.add_apply]
    rw [ha, hb, map_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [applyDerivative_ae μ D (c • a), applyDerivative_ae μ D a,
      Lp.coeFn_smul c (applyDerivative μ D a)] with x hca ha hs
    change (applyDerivative μ D (c • a)) x = (c • applyDerivative μ D a) x
    rw [hca, hs]
    simp only [Pi.smul_apply]
    rw [ha, map_smul]

/-- This is a concrete bounded derivative with values in the actual L² function space. -/
def derivativeMap (D : Lp (P →L[ℝ] V) 2 μ) : P →L[ℝ] Lp V 2 μ :=
  (derivativeLinear μ D).mkContinuous ‖D‖ (applyDerivative_norm_le μ D)

theorem derivativeMap_ae (D : Lp (P →L[ℝ] V) 2 μ) (a : P) :
    derivativeMap μ D a =ᵐ[μ] fun x => D x a := applyDerivative_ae μ D a

theorem derivativeMap_norm_le (D : Lp (P →L[ℝ] V) 2 μ) : ‖derivativeMap μ D‖ ≤ ‖D‖ :=
  (derivativeMap μ D).opNorm_le_bound (norm_nonneg D) (applyDerivative_norm_le μ D)

end EulerLpDerivative
