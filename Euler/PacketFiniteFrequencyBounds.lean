module
import Mathlib.Analysis.BoxIntegral.Partition.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Batteries.Data.MLList.Basic
import Batteries.Lean.Expr
import Mathlib.Analysis.BoxIntegral.Box.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Monotone.Odd
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Algebra.AlgebraNF
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Tactic.ReduceModChar.Ext
import Mathlib.Topology.ContinuousMap.Polynomial
import Aesop.Tree.Data
import Mathlib.NumberTheory.Zsqrtd.Basic
import Std.Time.DateTime
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Frequency guards turn the finite geometric remainder into fixed polynomial bounds. -/

namespace EulerPacketFiniteFrequency


theorem fourth_power_le_frequency (k B : ℝ) (hk : 1 ≤ k) (hB0 : 0 ≤ B)
    (hB : B ≤ k^(1/100 : ℝ)) : B^4 ≤ k := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  calc
    _ ≤ (k^(1/100 : ℝ))^4 := pow_le_pow_left₀ hB0 hB 4
    _ = k^((1/100 : ℝ)*4) := (Real.rpow_mul_natCast hk0 _ _).symm
    _ ≤ k^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    _ = k := Real.rpow_one k

theorem normalized_low_high_le (k B C₁ C₂ : ℝ) (hk : 2 ≤ k) (hC₂ : 0 ≤ C₂)
    (hB4 : B^4 ≤ k) :
    k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) ≤ C₁+C₂+1 := by
  have hk0 : 0 < k := by linarith
  have he : k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) = C₁+C₂/k+2*B^4/k^2 := by
    field_simp
  have hc : C₂/k ≤ C₂ := (div_le_iff₀ hk0).mpr (by nlinarith)
  have ht : 2*B^4/k^2 ≤ 1 := (div_le_one (sq_pos_of_pos hk0)).mpr (by nlinarith)
  rw [he]
  linarith

theorem remainder_low_high_le (k B C₂ : ℝ) (hk : 0 < k) (hB4 : B^4 ≤ k) :
    (k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 ≤ (C₂+2)/k^2 := by
  have he : (k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 = (C₂+2*B^4/k)/k^2 := by
    field_simp
  have ht : 2*B^4/k ≤ 2 := (div_le_iff₀ hk).mpr (by linarith)
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg k)

end EulerPacketFiniteFrequency
