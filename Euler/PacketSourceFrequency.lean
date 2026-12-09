module

public import Euler.PacketCorrectionScalar
public import Euler.PacketCorrectionConstants
public import Euler.PacketFiniteAssemblyBounds
public import Euler.PacketFiniteProfileBounds
public import Euler.PacketMeanGradeBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Nat

@[expose] public section

/-! The literal source truncation floor(k^ϑ), ϑ=10⁻⁶, meets the packet
and correction guards from finitely many fixed-cost bounds. -/

noncomputable section

namespace EulerPacketSourceFrequency

open Real Filter EulerPacketCoarseMajorant EulerPacketCorrectionScalar

def theta : ℝ := 1/1000000
def expansion (k : ℝ) : ℝ := k^theta
def truncation (k : ℝ) : ℕ := floor (expansion k)
def smallPower (k : ℝ) : ℝ := k^(theta/100)

theorem truncation_bounds k (hk : 1 ≤ k) :
    1 ≤ truncation k ∧ expansion k-1 ≤ (truncation k : ℝ) ∧
      (truncation k : ℝ) ≤ expansion k := by
  have hx : 1 ≤ expansion k := one_le_rpow hk (by norm_num [theta])
  exact ⟨(one_le_floor_iff _).2 hx,(sub_one_lt_floor _).le,
    floor_le (zero_le_one.trans hx)⟩

theorem smallPower_le_gradeCap k (hk : 1 ≤ k) : smallPower k ≤ k^(1/100 : ℝ) :=
  rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

theorem tailBase_frequency R H C k (hC : 0 ≤ C) (hk : 1 ≤ k)
    (hc : tailPolynomialConstant R H C ≤ smallPower k) :
    tailBase R H C (truncation k) ≤ k^(1/100 : ℝ) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨hn,_,hnx⟩ := truncation_bounds k hk
  calc
    _ ≤ tailPolynomialConstant R H C*(truncation k : ℝ)^222 :=
      tailBase_polynomial_bound R H C hC _ hn
    _ ≤ smallPower k*(expansion k)^222 :=
      mul_le_mul hc (pow_le_pow_left₀ (cast_nonneg _) hnx 222)
        (by positivity) (rpow_pos_of_pos hk0 _).le
    _ = k^(theta/100+theta*222) := by
      unfold smallPower expansion
      rw [← rpow_mul_natCast hk0.le,← rpow_add hk0]
      norm_num
    _ ≤ k^(1/100 : ℝ) := rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

theorem correction_guards C T D ρ0 k (hk : 1 ≤ k) (hρ : 0 < ρ0)
    (hX : 64 ≤ expansion k) (hlog : 1 ≤ log k)
    (hgrowth : 12*C*T ≤ smallPower k)
    (hdrift : 8*C*T*D/ρ0 ≤ smallPower k)
    (herror : 8*C*T/ρ0 ≤ smallPower k) :
    2*residual k (expansion k)*exp (3*C*T) ≤ delta (expansion k)/2 ∧
      2*C*(D/k+delta (expansion k))*T ≤ ρ0/2 := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  constructor
  have smallPower_le_expansion (k : ℝ) (hk : 1 ≤ k) : smallPower k ≤ expansion k := rpow_le_rpow_of_exponent_le hk (by norm_num [theta])
  · grind [residual_small]
  · apply radius_decay C T D ρ0 k (expansion k) hk0
    · have hh := (div_le_iff₀ hρ).1 (hdrift.trans ((fun k hk ↦ show smallPower k ≤ k by
        simpa [rpow_one,smallPower] using
          rpow_le_rpow_of_exponent_le (x := k) hk (by norm_num [theta] : theta/100 ≤ 1)) k hk))
      linarith only [hh]
    · have hh := (div_le_iff₀ hρ).1 (herror.trans ((fun k hk ↦ show smallPower k ≤ exp (sqrt (expansion k)) by
        have hx : 0 ≤ expansion k := ((rpow_pos_of_pos hk _ : 0 < expansion k)).le
        have hl := log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1/2)
        rw [← sqrt_eq_rpow] at hl
        have hlog : log (expansion k)=theta*log k := log_rpow hk theta
        have hs := sqrt_nonneg (expansion k)
        unfold smallPower
        rw [rpow_def_of_pos hk]
        apply exp_le_exp.2
        rw [hlog] at hl
        linarith only [hl,hs]) k hk0))
      linarith only [hh]

/-- Every finite list of fixed source costs fits the required very small
power after one sufficiently large frequency choice. -/
theorem fixed_costs_eventually (cost : Finset ℝ) :
    ∀ᶠ k in atTop, 4 ≤ k ∧ 64 ≤ expansion k ∧ 1 ≤ log k ∧
      ∀ c ∈ cost, c ≤ smallPower k := by
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (_root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta)).eventually_ge_atTop 64,
    tendsto_log_atTop.eventually_ge_atTop 1,(show ∀ᶠ k in atTop, ∀ c ∈ cost, c ≤ smallPower k by
        apply (Finset.eventually_all cost).2
        intro c _
        exact (_root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta/100)).eventually_ge_atTop c)] with k hk hx hl hc
  exact ⟨hk,hx,hl,hc⟩

end EulerPacketSourceFrequency
