module
import Mathlib.Analysis.BoxIntegral.Partition.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.UniformSpace.Closeds
import Batteries.Data.MLList.Basic
import Batteries.Lean.Expr
import Mathlib.Analysis.BoxIntegral.Box.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Monotone.Odd
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Tactic.ReduceModChar.Ext
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Sets.VietorisTopology
import Aesop.Tree.Data
import Mathlib.NumberTheory.Zsqrtd.Basic
import Std.Time.DateTime
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Strong Cauchy convergence from a quadratic norm estimate in complete-space arguments. -/

namespace EulerQuadraticCauchy

open scoped Topology

/-- Replacing three vectors by equal vectors preserves a quadratic norm estimate. -/
theorem transport_quadratic_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (a b : ℝ) (x x' : X) (y y' : Y) (z z' : Z)
    (hx : x=x') (hy : y=y') (hz : z=z')
    (h : ‖x‖^2 ≤ a*‖y‖^2+b*‖z‖^2) : ‖x'‖^2 ≤ a*‖y'‖^2+b*‖z'‖^2 := by
  subst x'; subst y'; subst z'; exact h

/-- A sequence whose squared differences are bounded by two Cauchy-sequence differences is Cauchy. -/
theorem cauchy_of_quadratic_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (U : ℕ → X) (F : ℕ → Y) (V : ℕ → Z) (a b : ℝ)
    (hu : CauchySeq U) (hf : CauchySeq F)
    (hb : ∀ n m, ‖V n-V m‖^2 ≤ a*‖U n-U m‖^2 + b*‖F n-F m‖^2) : CauchySeq V := by
  have hU : Filter.Tendsto (fun p : ℕ×ℕ => ‖U p.1-U p.2‖) Filter.atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp hu
  have hF : Filter.Tendsto (fun p : ℕ×ℕ => ‖F p.1-F p.2‖) Filter.atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp hf
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simp only [dist_eq_norm]
  apply squeeze_zero (fun p : ℕ×ℕ => norm_nonneg (V p.1-V p.2)) (fun p : ℕ×ℕ => Real.le_sqrt_of_sq_le (hb p.1 p.2))
  have hlim := ((hU.pow 2).const_mul a).add ((hF.pow 2).const_mul b)
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero, Real.sqrt_zero] using hlim.sqrt

end EulerQuadraticCauchy
