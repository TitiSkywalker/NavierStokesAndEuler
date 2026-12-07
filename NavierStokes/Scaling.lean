module

public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc

@[expose] public section

/-!
# Exact core and carrier scaling

Real-power identities and the integer-frequency estimate in Appendix A,
Proposition A.2 and Remark 8.6 of the candidate manuscript. These are scalar
scaling facts; they do not supply a Navier--Stokes solution or analytic estimates
for its profiles. The arbitrary envelope is kept in the carrier Reynolds product.
-/

noncomputable section

namespace NavierStokes.Scaling

/-- The integer carrier frequency is the natural ceiling of `ε ^ (-1/2)`. -/
def carrierFrequency (ε : ℝ) : ℕ := ⌈ε ^ (-(1 / 2 : ℝ))⌉₊

theorem inverse_sqrt_power {ε : ℝ} (hε : 0 < ε) :
    ε ^ (-(1 / 2 : ℝ)) = (Real.sqrt ε)⁻¹ := by
  rw [Real.rpow_neg hε.le, Real.sqrt_eq_rpow]

/-- Integer rounding changes `k √ε` by at most `√ε`. -/
theorem carrier_frequency_sqrt_bounds {ε : ℝ} (hε : 0 < ε) :
    1 ≤ (carrierFrequency ε : ℝ) * Real.sqrt ε ∧
      (carrierFrequency ε : ℝ) * Real.sqrt ε ≤ 1 + Real.sqrt ε := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hp : 0 ≤ ε ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hε _).le
  have hc : ε ^ (-(1 / 2 : ℝ)) * Real.sqrt ε = 1 := by
    rw [inverse_sqrt_power hε, inv_mul_cancel₀ hs.ne']
  constructor
  · have hl := mul_le_mul_of_nonneg_right
      (Nat.le_ceil (ε ^ (-(1 / 2 : ℝ)))) hs.le
    simpa only [carrierFrequency, hc] using hl
  · have hu := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hp).le hs.le
    calc
      (carrierFrequency ε : ℝ) * Real.sqrt ε ≤
          (ε ^ (-(1 / 2 : ℝ)) + 1) * Real.sqrt ε := hu
      _ = 1 + Real.sqrt ε := by rw [add_mul, hc, one_mul]

theorem carrier_frequency_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (carrierFrequency ε : ℝ) := by
  have h := (carrier_frequency_sqrt_bounds hε).1
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  nlinarith

/-- The lower and upper viscosity bounds include the integer ceiling error. -/
theorem carrier_viscosity_bounds {ε : ℝ} (hε : 0 < ε) :
    1 ≤ ε * (carrierFrequency ε : ℝ) ^ 2 ∧
      ε * (carrierFrequency ε : ℝ) ^ 2 ≤ (1 + Real.sqrt ε) ^ 2 := by
  obtain ⟨hl, hu⟩ := carrier_frequency_sqrt_bounds hε
  have hk : 0 ≤ (carrierFrequency ε : ℝ) * Real.sqrt ε := by positivity
  have heq : ((carrierFrequency ε : ℝ) * Real.sqrt ε) ^ 2 =
      ε * (carrierFrequency ε : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hε.le]
    ring
  constructor
  · have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hk).mpr hl
    simpa only [one_pow, heq] using hsq
  · have hsq := (sq_le_sq₀ hk (by positivity : 0 ≤ 1 + Real.sqrt ε)).mpr hu
    simpa only [heq] using hsq

theorem one_add_sqrt_sq_le_four {ε : ℝ} (hε₁ : ε ≤ 1) :
    (1 + Real.sqrt ε) ^ 2 ≤ 4 := by
  have hs : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε₁
  have hs₀ := Real.sqrt_nonneg ε
  nlinarith

/-- The manuscript's complete inequality, for `0 < ε ≤ 1`. -/
theorem order_one_viscosity {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ ε * (carrierFrequency ε : ℝ) ^ 2 ∧
      ε * (carrierFrequency ε : ℝ) ^ 2 ≤ (1 + Real.sqrt ε) ^ 2 ∧
      (1 + Real.sqrt ε) ^ 2 ≤ 4 := by
  exact ⟨(carrier_viscosity_bounds hε).1, (carrier_viscosity_bounds hε).2,
    one_add_sqrt_sq_le_four hε₁⟩

theorem reciprocal_frequency_bounds {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    Real.sqrt ε / 2 ≤ 1 / (carrierFrequency ε : ℝ) ∧
      1 / (carrierFrequency ε : ℝ) ≤ Real.sqrt ε := by
  obtain ⟨hl, hu⟩ := carrier_frequency_sqrt_bounds hε
  have hk := carrier_frequency_pos hε
  have hs : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε₁
  constructor
  · apply (le_div_iff₀ hk).mpr
    linarith
  · apply (div_le_iff₀ hk).mpr
    linarith

end NavierStokes.Scaling
