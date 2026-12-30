module
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Sets.VietorisTopology
import Batteries.Data.MLList.Basic
import Batteries.Lean.Expr
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Monotone.Odd
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Tactic.ReduceModChar.Ext
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Local boundedness, continuity, and differentiation derived from an exact operator resolvent identity. -/

noncomputable section

namespace EulerResolventCalculus

open scoped Topology

variable {R : Type*} [NormedRing R]

/-- An exact resolvent identity gives a local inverse bound without assuming a uniform inverse estimate. -/
theorem local_norm_bound (P Q M N : R) (hres : Q - P = Q * ((M - N) * P))
    (hsmall : ‖M - N‖ * ‖P‖ ≤ 1 / 2) : ‖Q‖ ≤ 2 * ‖P‖ := by
  have hresnorm : ‖Q - P‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) := by
    rw [hres]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))
  have hhalf : ‖Q - P‖ ≤ ‖Q‖ / 2 :=
    hresnorm.trans ((mul_le_mul_of_nonneg_left hsmall (norm_nonneg Q)).trans_eq (by ring))
  have htri : ‖Q‖ ≤ ‖Q - P‖ + ‖P‖ := by
    calc
      ‖Q‖ = ‖Q - P + P‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The exact resolvent identity yields a local Lipschitz estimate using only the reference inverse norm. -/
theorem local_difference_bound (P Q M N : R) (hres : Q - P = Q * ((M - N) * P))
    (hsmall : ‖M - N‖ * ‖P‖ ≤ 1 / 2) :
    ‖Q - P‖ ≤ (2 * ‖P‖ ^ 2) * ‖M - N‖ := by
  have hQ := local_norm_bound P Q M N hres hsmall
  rw [hres]
  calc
    ‖Q * ((M - N) * P)‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))
    _ ≤ (2 * ‖P‖) * (‖M - N‖ * ‖P‖) :=
      mul_le_mul_of_nonneg_right hQ (mul_nonneg (norm_nonneg _) (norm_nonneg P))
    _ = _ := by ring

/-- Continuity of the coefficient operator implies continuity of actual resolvents, with no separate inverse-continuity assumption. -/
theorem continuousAt_of_resolvent {α : Type*} [TopologicalSpace α] (P M : α → R)
    (hres : ∀ s t, P s - P t = P s * ((M t - M s) * P t)) (t : α)
    (hM : ContinuousAt M t) : ContinuousAt P t := by
  have hdelta : Filter.Tendsto (fun s => ‖M t - M s‖) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hM.const_sub (M t)).norm
  have hsmall : ∀ᶠ s in 𝓝 t, ‖M t - M s‖ * ‖P t‖ ≤ 1 / 2 := by
    have hlim : Filter.Tendsto (fun s => ‖M t - M s‖ * ‖P t‖) (𝓝 t) (𝓝 0) := by
      simpa only [zero_mul] using hdelta.mul_const ‖P t‖
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hbound : ∀ᶠ s in 𝓝 t, ‖P s - P t‖ ≤ (2 * ‖P t‖ ^ 2) * ‖M t - M s‖ :=
    hsmall.mono fun s hs => local_difference_bound (P t) (P s) (M t) (M s) (hres s t) hs
  have hlim : Filter.Tendsto (fun s => (2 * ‖P t‖ ^ 2) * ‖M t - M s‖) (𝓝 t) (𝓝 0) := by
    simpa only [mul_zero] using hdelta.const_mul (2 * ‖P t‖ ^ 2)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

variable [NormedAlgebra ℝ R]

end EulerResolventCalculus
