module
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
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
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
import Mathlib.Topology.Homotopy.Basic
import Batteries.Data.MLList.Basic
import Batteries.Lean.Expr
import Mathlib.Analysis.BoxIntegral.Partition.Split
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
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
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.PartitionOfUnity
import Mathlib.NumberTheory.Zsqrtd.Basic
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Pointwise multilinear L² fields define genuine bounded multilinear maps into L². -/

noncomputable section


namespace EulerLpDerivative

open MeasureTheory Filter

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X) (n : ℕ)

def multilinearBundling : Lp (P [×n]→L[ℝ] V) 2 μ →L[ℝ] (P [×n]→L[ℝ] Lp V 2 μ) := by
  let ev : P [×n]→L[ℝ] ((P [×n]→L[ℝ] V) →L[ℝ] V) :=
    (ContinuousLinearMap.id ℝ (P [×n]→L[ℝ] V)).flipMultilinear
  let lift : ((P [×n]→L[ℝ] V) →L[ℝ] V) →L[ℝ]
      (Lp (P [×n]→L[ℝ] V) 2 μ →L[ℝ] Lp V 2 μ) :=
    ContinuousLinearMap.compLpL₂ (𝕜 := ℝ) (E := P [×n]→L[ℝ] V) (F := V)
      (G := (P [×n]→L[ℝ] V) →L[ℝ] V) 2 μ
      (ContinuousLinearMap.id ℝ ((P [×n]→L[ℝ] V) →L[ℝ] V))
  exact (lift.compContinuousMultilinearMap ev).flipLinear

theorem multilinearBundling_ae (D : Lp (P [×n]→L[ℝ] V) 2 μ) (v : Fin n → P) :
    multilinearBundling (P := P) (V := V) μ n D v =ᵐ[μ] fun x => D x v := by
  let L : (P [×n]→L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (P [×n]→L[ℝ] V)).flipMultilinear v
  exact ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
    (E := P [×n]→L[ℝ] V) (F := V) (σ := RingHom.id ℝ) L D

end EulerLpDerivative
