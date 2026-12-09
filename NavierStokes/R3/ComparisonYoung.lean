module

public import Aesop.BuiltinRules
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Util.Notation3
open Real

@[expose] public section

/-!
# Scalar absorption for the whole-space comparison estimate

The constants in these estimates are uniform in the cutoff radius and in the
nonnegative quantity that will represent a weighted gradient norm. All
fractional powers have real exponents.
-/


noncomputable section

open Filter

namespace NavierStokesR3.ComparisonYoung

/-- Every nonnegative subquadratic power can be absorbed into an arbitrarily
small multiple of the square, with a constant independent of the argument. -/
theorem exists_rpow_absorption {C δ p : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp2 : p < 2) :
    ∃ D ≥ 0, ∀ A ≥ 0, C * A ^ p ≤ δ * A ^ 2 + D := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (by linarith : 0 < 2 - p)).eventually
      (eventually_ge_atTop (C / δ)) : ∀ᶠ A in atTop, C / δ ≤ A ^ (2 - p))
  let K : ℝ := max 1 b
  have hD : 0 ≤ C * K ^ p := mul_nonneg hC (rpow_nonneg (le_trans zero_le_one (le_max_left _ _) : 0 ≤ K) _)
  refine ⟨C * K ^ p, hD, ?_⟩
  intro A hA
  by_cases hAK : A ≤ K
  · calc
      C * A ^ p ≤ C * K ^ p :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow hA hAK hp0) hC
      _ ≤ δ * A ^ 2 + C * K ^ p :=
        le_add_of_nonneg_left (mul_nonneg hδ.le (sq_nonneg A))
  · have hKA : K ≤ A := le_of_lt (lt_of_not_ge hAK)
    calc
      C * A ^ p ≤ (A ^ (2 - p) * δ) * A ^ p :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).1 (hb A ((le_max_right 1 b).trans hKA)) : C ≤ A ^ (2 - p) * δ) (rpow_nonneg hA _)
      _ = δ * (A ^ (2 - p) * A ^ p) := by ring
      _ = δ * A ^ 2 := by rw [(show A ^ (2 - p) * A ^ p = A ^ 2 by
          rw [← rpow_add (lt_of_lt_of_le zero_lt_one
              ((le_max_left 1 b).trans hKA) : 0 < A)]
          norm_num)]
      _ ≤ δ * A ^ 2 + C * K ^ p := le_add_of_nonneg_right hD

/-- The same absorption estimate is uniform for a fixed unit shift. -/
theorem exists_shifted_rpow_absorption {C δ p : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp2 : p < 2) :
    ∃ D ≥ 0, ∀ A ≥ 0, C * (A + 1) ^ p ≤ δ * A ^ 2 + D := by
  obtain ⟨D, hD, hB⟩ := exists_rpow_absorption hC (half_pos hδ) hp0 hp2
  refine ⟨D + δ, add_nonneg hD hδ.le, ?_⟩
  intro A hA
  have hE := hB (A + 1) (by linarith)
  have hF := mul_le_mul_of_nonneg_left (show (A + 1) ^ 2 ≤ 2 * A ^ 2 + 2 by linarith [sq_nonneg (A - 1)]) (half_pos hδ).le
  linarith

/-- Scalar Young absorption of all cutoff remainders. The same nonnegative
constant works for every nonnegative gradient norm and every radius at least
one. -/
theorem exists_cutoff_absorption {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ D ≥ 0, ∀ A ≥ 0, ∀ R ≥ 1,
      C * ((A + R⁻¹) ^ (1 / 2 : ℝ) + 1) *
          (R⁻¹ * A + R ^ (-2 : ℝ)) +
        C * R ^ (-7 / 4 : ℝ) * (A + R⁻¹) ^ (3 / 4 : ℝ) +
        C * R⁻¹ * (A + R⁻¹) ^ (3 / 2 : ℝ) ≤
          δ * A ^ 2 + D / R := by
  obtain ⟨D, hD, hE⟩ := (fun {C δ p : ℝ}
      (hC : 0 ≤ C) (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp2 : p < 2) ↦ show ∃ D ≥ 0, ∀ A ≥ 0, ∀ R ≥ 1,
        C / R * (A + 1) ^ p ≤ δ * A ^ 2 + D / R by
      obtain ⟨D, hD, hE⟩ := exists_shifted_rpow_absorption hC hδ hp0 hp2
      refine ⟨D, hD, ?_⟩
      intro A hA R hR
      have hB : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hI : R⁻¹ ≤ 1 := (inv_le_one₀ hB).2 hR
      have hK := mul_le_mul_of_nonneg_right (hE A hA) ((inv_pos.2 hB).le : 0 ≤ R⁻¹)
      have hJ := mul_le_mul_of_nonneg_left hI
        (mul_nonneg hδ.le (sq_nonneg A))
      simp only [div_eq_mul_inv]
      linarith)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC) hδ
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  exact ⟨D, hD, fun A hA R hR =>
    ((fun {C A R : ℝ}
      (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 1 ≤ R) ↦ show C * ((A + R⁻¹) ^ (1 / 2 : ℝ) + 1) *
          (R⁻¹ * A + R ^ (-2 : ℝ)) +
        C * R ^ (-7 / 4 : ℝ) * (A + R⁻¹) ^ (3 / 4 : ℝ) +
        C * R⁻¹ * (A + R⁻¹) ^ (3 / 2 : ℝ) ≤
          4 * C / R * (A + 1) ^ (3 / 2 : ℝ) by
        have hB : 0 < R := lt_of_lt_of_le zero_lt_one hR
        have hF : 0 ≤ R⁻¹ := (inv_pos.2 hB).le
        have hx : 0 ≤ A + R⁻¹ := add_nonneg hA hF
        have hxB : A + R⁻¹ ≤ A + 1 := add_le_add_right ((inv_le_one₀ hB).2 hR : R⁻¹ ≤ 1) A
        have hB1 : 1 ≤ A + 1 := by linarith
        have hH : 0 < A + 1 := by linarith
        have hR2 : R ^ (-2 : ℝ) ≤ R⁻¹ := by
          simpa only [rpow_neg_one] using
            (rpow_le_rpow_of_exponent_le hR (by norm_num : (-2 : ℝ) ≤ -1))
        have hG : 0 ≤ R⁻¹ * A + R ^ (-2 : ℝ) :=
          add_nonneg (mul_nonneg hF hA) (rpow_nonneg hB.le _)
        simp only [div_eq_mul_inv]
        linarith only [(mul_le_mul_of_nonneg_left (show ((A + R⁻¹) ^ (1 / 2 : ℝ) + 1) *
            (R⁻¹ * A + R ^ (-2 : ℝ)) ≤ 2 * R⁻¹ * (A + 1) ^ (3 / 2 : ℝ) by
            calc
              _ ≤ (2 * (A + 1) ^ (1 / 2 : ℝ)) * (R⁻¹ * (A + 1)) :=
                mul_le_mul (show (A + R⁻¹) ^ (1 / 2 : ℝ) + 1 ≤
            2 * (A + 1) ^ (1 / 2 : ℝ) by
                    have hL := rpow_le_rpow hx hxB (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    have hM := one_le_rpow hB1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    linarith) (show R⁻¹ * A + R ^ (-2 : ℝ) ≤ R⁻¹ * (A + 1) by linarith) hG
                  (mul_nonneg (by norm_num) (rpow_nonneg hH.le _))
              _ = 2 * R⁻¹ * ((A + 1) ^ (1 / 2 : ℝ) * (A + 1)) := by ring
              _ = _ := by rw [(show (A + 1) ^ (1 / 2 : ℝ) * (A + 1) =
            (A + 1) ^ (3 / 2 : ℝ) by
                  rw [← rpow_add_one hH.ne']
                  norm_num)]) hC), (mul_le_mul_of_nonneg_left
            (mul_le_mul (show R ^ (-7 / 4 : ℝ) ≤ R⁻¹ by
                simpa only [rpow_neg_one] using
                  (rpow_le_rpow_of_exponent_le hR (by norm_num : (-7 / 4 : ℝ) ≤ -1))) ((rpow_le_rpow hx hxB (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans
                (rpow_le_rpow_of_exponent_le hB1
                  (by norm_num : (3 / 4 : ℝ) ≤ 3 / 2)) : (A + R⁻¹) ^ (3 / 4 : ℝ) ≤
              (A + 1) ^ (3 / 2 : ℝ)) (rpow_nonneg hx _) hF) hC), (mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxB (by norm_num : (0 : ℝ) ≤ 3 / 2) : (A + R⁻¹) ^ (3 / 2 : ℝ) ≤
            (A + 1) ^ (3 / 2 : ℝ)) (mul_nonneg hC hF))]) hC hA hR).trans (hE A hA R hR)⟩

end NavierStokesR3.ComparisonYoung

end
end

-- merged from NavierStokes/R3/ComparisonRateBound.lean
section
@[expose] public section

/-!
# A uniform rate bound from the localized energy estimate

The Sobolev estimate for the cutoff velocity contains fixed multiplicative
constants. They are absorbed into a single coefficient before applying the
uniform Young estimate. The resulting error decays as `1 / R`, and no sign
condition on the energy coefficient or energy value is used.
-/


noncomputable section

namespace NavierStokesR3.ComparisonRateBound

theorem rpow_le_square_mul_rpow {B Q x p : ℝ}
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hQ : 1 ≤ Q) (hBQ : B ≤ Q * x)
    (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    B ^ p ≤ Q ^ 2 * x ^ p := by
  calc
    B ^ p ≤ (Q * x) ^ p := rpow_le_rpow hB hBQ hp0
    _ = Q ^ p * x ^ p := mul_rpow (zero_le_one.trans hQ : 0 ≤ Q) hx
    _ ≤ Q ^ (2 : ℝ) * x ^ p := mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hQ hp2) (rpow_nonneg hx _)
    _ = Q ^ 2 * x ^ p := by rw [rpow_two]

/-- One radius-independent constant turns the full localized energy inequality
into the differential inequality required by Gronwall. -/
theorem exists_uniform_rate_bound {C0 C1 C2 S M}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hS : 0 ≤ S) (hM : 0 ≤ M) :
    ∃ D ≥ 0, ∀ R ≥ 1, ∀ A ≥ 0, ∀ B ≥ 0, B ≤ S * (A + M / R) →
      ∀ E E' G,
        (1 / 2 : ℝ) * E' + A ^ 2 ≤ G * E + C0 / R ^ 2 +
          C1 / R * B ^ (3 / 2 : ℝ) +
          C2 * ((B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
            R ^ (-7 / 4 : ℝ) * B ^ (3 / 4 : ℝ)) →
        E' ≤ 2 * G * E + D / R := by
  obtain ⟨D, hD, hK⟩ := (fun {C1 C2 S M δ : ℝ}
      (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hS : 0 ≤ S) (hM : 0 ≤ M)
      (hδ : 0 < δ) ↦ show ∃ D ≥ 0, ∀ R ≥ 1, ∀ A ≥ 0, ∀ B ≥ 0, B ≤ S * (A + M / R) →
        C1 / R * B ^ (3 / 2 : ℝ) +
          C2 * ((B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
            R ^ (-7 / 4 : ℝ) * B ^ (3 / 4 : ℝ)) ≤ δ * A ^ 2 + D / R by
      let Q : ℝ := max 1 (S * max 1 M)
      have hQ1 : 1 ≤ Q := le_max_left _ _
      have hJ : S * M ≤ Q :=
        (mul_le_mul_of_nonneg_left (le_max_right 1 M) hS).trans (le_max_right _ _)
      have hQ0 : 0 ≤ Q := (mul_nonneg hS hM).trans hJ
      let C : ℝ := (C1 + C2) * Q ^ 2
      have hI : C2 * Q ^ 2 ≤ C :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1) (sq_nonneg _)
      obtain ⟨D, hD, hF⟩ := ComparisonYoung.exists_cutoff_absorption (mul_nonneg (add_nonneg hC1 hC2) (sq_nonneg _) : 0 ≤ C) hδ
      refine ⟨D, hD, ?_⟩
      intro R hR A hA B hB hC
      have hE : 0 < R := zero_lt_one.trans_le hR
      have hG : 0 ≤ R⁻¹ := (inv_pos.2 hE).le
      let x : ℝ := A + R⁻¹
      have hx : 0 ≤ x := add_nonneg hA hG
      have hBQ : B ≤ Q * x := by
        calc
          B ≤ S * (A + M / R) := hC
          _ = S * A + (S * M) * R⁻¹ := by ring
          _ ≤ Q * A + Q * R⁻¹ := add_le_add
            (mul_le_mul_of_nonneg_right (show S ≤ Q by
                calc
                  S = S * 1 := by ring
                  _ ≤ S * max 1 M := mul_le_mul_of_nonneg_left (le_max_left _ _) hS
                  _ ≤ Q := le_max_right _ _) hA)
            (mul_le_mul_of_nonneg_right hJ hG)
          _ = Q * x := by dsimp [x]; ring
      exact (show C1 / R * B ^ (3 / 2 : ℝ) +
          C2 * ((B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
            R ^ (-7 / 4 : ℝ) * B ^ (3 / 4 : ℝ)) ≤
          C * (x ^ (1 / 2 : ℝ) + 1) * (R⁻¹ * A + R ^ (-2 : ℝ)) +
            C * R ^ (-7 / 4 : ℝ) * x ^ (3 / 4 : ℝ) +
            C * R⁻¹ * x ^ (3 / 2 : ℝ) by
          linarith only [(show C2 * ((B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2)) ≤
          C * (x ^ (1 / 2 : ℝ) + 1) * (R⁻¹ * A + R ^ (-2 : ℝ)) by
              rw [(show A / R + 1 / R ^ 2 = R⁻¹ * A + R ^ (-2 : ℝ) by
                  rw [(show R ^ (-2 : ℝ) = 1 / R ^ 2 by rw [rpow_neg hE.le, rpow_two, one_div])]
                  ring), ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (show C2 * (B ^ (1 / 2 : ℝ) + 1) ≤ C * (x ^ (1 / 2 : ℝ) + 1) by
                  calc
                    _ ≤ C2 * (Q ^ 2 * (x ^ (1 / 2 : ℝ) + 1)) :=
                      mul_le_mul_of_nonneg_left (show B ^ (1 / 2 : ℝ) + 1 ≤ Q ^ 2 * (x ^ (1 / 2 : ℝ) + 1) by
                          calc
                            _ ≤ Q ^ 2 * x ^ (1 / 2 : ℝ) + Q ^ 2 := add_le_add (rpow_le_square_mul_rpow hB hx hQ1 hBQ (by norm_num) (by norm_num) : B ^ (1 / 2 : ℝ) ≤ Q ^ 2 * x ^ (1 / 2 : ℝ)) (show 1 ≤ Q ^ 2 by linarith [sq_nonneg (Q - 1)])
                            _ = _ := by ring) hC2
                    _ = (C2 * Q ^ 2) * (x ^ (1 / 2 : ℝ) + 1) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_right hI (by positivity)) (add_nonneg (mul_nonneg hG hA) (rpow_nonneg hE.le _) : 0 ≤ R⁻¹ * A + R ^ (-2 : ℝ))), (show C2 * (R ^ (-7 / 4 : ℝ) * B ^ (3 / 4 : ℝ)) ≤
            C * R ^ (-7 / 4 : ℝ) * x ^ (3 / 4 : ℝ) by
              calc
                _ = (C2 * R ^ (-7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) := by ring
                _ ≤ (C2 * R ^ (-7 / 4 : ℝ)) * (Q ^ 2 * x ^ (3 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (rpow_le_square_mul_rpow hB hx hQ1 hBQ (by norm_num) (by norm_num) : B ^ (3 / 4 : ℝ) ≤ Q ^ 2 * x ^ (3 / 4 : ℝ)) (mul_nonneg hC2 (rpow_nonneg hE.le _))
                _ = (C2 * Q ^ 2) * (R ^ (-7 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by ring
                _ ≤ C * (R ^ (-7 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hI (by positivity)
                _ = _ := by ring), (show C1 / R * B ^ (3 / 2 : ℝ) ≤
            C * R⁻¹ * x ^ (3 / 2 : ℝ) by
              calc
                _ ≤ C1 / R * (Q ^ 2 * x ^ (3 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (rpow_le_square_mul_rpow hB hx hQ1 hBQ (by norm_num) (by norm_num) : B ^ (3 / 2 : ℝ) ≤ Q ^ 2 * x ^ (3 / 2 : ℝ)) (div_nonneg hC1 hE.le)
                _ = (C1 * Q ^ 2) * (R⁻¹ * x ^ (3 / 2 : ℝ)) := by ring
                _ ≤ C * (R⁻¹ * x ^ (3 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2) (sq_nonneg _) : C1 * Q ^ 2 ≤ C) (by positivity)
                _ = _ := by ring)]).trans (hF A hA R hR)) hC1 hC2 hS hM
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨2 * (C0 + D), by positivity, ?_⟩
  intro R hR A hA B hB hC E E' G hH
  rw [(show 2 * (C0 + D) / R = 2 * (C0 / R + D / R) by ring)]
  linarith only [hH, (hK R hR A hA B hB hC), (div_le_div_of_nonneg_left hC0 (zero_lt_one.trans_le hR : 0 < R) (show R ≤ R ^ 2 by linarith [sq_nonneg (R - 1)]) : C0 / R ^ 2 ≤ C0 / R), sq_nonneg A]

end NavierStokesR3.ComparisonRateBound

end
