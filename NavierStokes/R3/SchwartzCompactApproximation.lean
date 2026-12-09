module

public import NavierStokes.R3.CompactSchwartz
public import NavierStokes.R3.ComparisonCutoffs
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Preprocessing
open Finset

@[expose] public section

/-!
# Compact support approximation in Schwartz space

Multiplying a Schwartz function by the fixed smooth cutoff at radius R gives a
compactly supported Schwartz function. Each seminorm of its error is bounded
by a fixed constant divided by R. Consequently compactly supported Schwartz
functions are dense, and continuous identities extend from compact tests.
-/


noncomputable section


open Set Filter Metric
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.SchwartzCompactApproximation
open scoped ContDiff Topology BigOperators

open ProblemStatement ComparisonCutoffs

/-- Multiplication by a compactly supported smooth cutoff. -/
def truncate (ψ : SchwartzMap Space ℂ) (R : ℝ) (hR : 0 < R) : SchwartzMap Space ℂ :=
  CompactSchwartz.ofCompactSupport (fun x => cutoff R x • ψ x)
    ((cutoff_smooth R).smul (ψ.smooth ⊤))
    (cutoff_hasCompactSupport hR).smul_right

@[simp] theorem truncate_apply ψ R hR
    x : truncate ψ R hR x = cutoff R x • ψ x := rfl

/-- One extra power in a Schwartz seminorm gives a uniform tail estimate. -/
theorem weighted_tail_le (ψ : SchwartzMap Space ℂ) {R} (hR : 0 < R)
    k m {x} (hx : R ≤ ‖x‖) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m ψ x‖ ≤
      SchwartzMap.seminorm ℂ (k + 1) m ψ / R := by
  apply (le_div_iff₀ hR).2
  calc
    (‖x‖ ^ k * ‖iteratedFDeriv ℝ m ψ x‖) * R
        ≤ (‖x‖ ^ k * ‖iteratedFDeriv ℝ m ψ x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m ψ x‖ := by rw [pow_succ]; ring
    _ ≤ SchwartzMap.seminorm ℂ (k + 1) m ψ :=
      SchwartzMap.le_seminorm ℂ (k + 1) m ψ x

/-- All derivatives of the cutoffs are bounded uniformly for radii at least one. -/
theorem uniform_cutoff_derivative_bound {R} (hR : 0 < R) (hRone : 1 ≤ R)
    m x :
    ‖iteratedFDeriv ℝ m (cutoff R) x‖ ≤ derivativeConstant m := by
  refine (cutoff_iteratedFDeriv_le hR m x).trans ?_
  apply (div_le_iff₀ (pow_pos hR m)).2
  calc
    derivativeConstant m = derivativeConstant m * 1 := by ring
    _ ≤ derivativeConstant m * R ^ m :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hRone) (derivativeConstant_pos m).le

/-- The fixed constant in the product's weighted tail estimate. -/
def productTailBound (ψ : SchwartzMap Space ℂ) (k m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * derivativeConstant i *
    SchwartzMap.seminorm ℂ (k + 1) (m - i) ψ

theorem productTailBound_nonneg ψ k m :
    0 ≤ productTailBound ψ k m := by
  unfold productTailBound
  exact sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (derivativeConstant_pos i).le)
      (apply_nonneg _ _)

/-- The fixed constant controlling the cutoff error. -/
def errorTailBound (ψ : SchwartzMap Space ℂ) (k m : ℕ) : ℝ :=
  productTailBound ψ k m + SchwartzMap.seminorm ℂ (k + 1) m ψ

theorem errorTailBound_nonneg ψ k m :
    0 ≤ errorTailBound ψ k m :=
  add_nonneg (productTailBound_nonneg ψ k m) (apply_nonneg _ _)

/-- A sequence of compactly supported smooth approximations. -/
def approximate (ψ : SchwartzMap Space ℂ) (n : ℕ) : SchwartzMap Space ℂ :=
  truncate ψ ((n : ℝ) + 1) (by positivity)

@[simp] theorem approximate_apply ψ n x :
    approximate ψ n x = cutoff ((n : ℝ) + 1) x • ψ x := rfl

/-- A continuous functional vanishing on compact tests vanishes on every Schwartz test. -/
theorem continuous_zero_of_compactSupport (F : SchwartzMap Space ℂ → ℂ)
    (hF : Continuous F)
    (hzero : ∀ ψ : SchwartzMap Space ℂ, HasCompactSupport (ψ : Space → ℂ) → F ψ = 0)
    ψ : F ψ = 0 := by
  have hB : Tendsto (fun n => F (approximate ψ n)) atTop (𝓝 (F ψ)) :=
    (hF.tendsto ψ).comp ((fun ψ ↦ show Tendsto (approximate ψ) atTop (𝓝 ψ) by
        apply ((schwartz_withSeminorms ℂ Space ℂ).tendsto_nhds_atTop (approximate ψ) ψ).2
        rintro ⟨k, m⟩ ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (errorTailBound ψ k m / ε)
        refine ⟨N, fun n hn => ?_⟩
        change SchwartzMap.seminorm ℂ k m (approximate ψ n - ψ) < ε
        have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hA : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
        refine ((fun ψ {R : ℝ}
            hR (hA : 1 ≤ R) (k m : ℕ) ↦ show SchwartzMap.seminorm ℂ k m (truncate ψ R hR - ψ) ≤ errorTailBound ψ k m / R by
            apply SchwartzMap.seminorm_le_bound ℂ k m _
              (div_nonneg (errorTailBound_nonneg ψ k m) hR.le)
            exact (fun ψ {R : ℝ}
                hR (hA : 1 ≤ R) (k m : ℕ) x ↦ show ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (truncate ψ R hR - ψ) x‖ ≤
                  errorTailBound ψ k m / R by
                change ‖x‖ ^ k *
                  ‖iteratedFDeriv ℝ m (fun y => truncate ψ R hR y - ψ y) x‖ ≤ _
                by_cases hx : ‖x‖ < R
                · have hC : {y | ‖y‖ < R} ∈ 𝓝 x :=
                    (isOpen_lt continuous_norm continuous_const).mem_nhds hx
                  have heq : (fun y => truncate ψ R hR y - ψ y) =ᶠ[𝓝 x]
                      (fun _ => (0 : ℂ)) := by
                    filter_upwards [hC] with y hy
                    simp [truncate_apply, cutoff_eq_one hR hy.le, one_smul, sub_self]
                  rw [(show iteratedFDeriv ℝ m (fun y => truncate ψ R hR y - ψ y) x = 0 by
                      simpa [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply]
                        using ((show (fun y => truncate ψ R hR y - ψ y) =ᶠ[𝓝[univ] x]
                      (fun _ => (0 : ℂ)) by simpa [nhdsWithin_univ] using heq).iteratedFDerivWithin_eq (𝕜 := ℝ) heq.self_of_nhds m)), norm_zero, mul_zero]
                  exact div_nonneg (errorTailBound_nonneg ψ k m) hR.le
                · have hx' : R ≤ ‖x‖ := le_of_not_gt hx
                  rw [(show (fun y => truncate ψ R hR y - ψ y) =
                      ((truncate ψ R hR : Space → ℂ) + ((-ψ : SchwartzMap Space ℂ) : Space → ℂ)) by
                      funext y
                      change truncate ψ R hR y - ψ y = truncate ψ R hR y + -(ψ y)
                      exact sub_eq_add_neg _ _)]
                  calc
                    _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (truncate ψ R hR) x‖ +
                        ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (-ψ : SchwartzMap Space ℂ) x‖ :=
                      by
                        rw [← mul_add]
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        rw [iteratedFDeriv_add_apply ((truncate ψ R hR).smooth _).contDiffAt ((-ψ).smooth _).contDiffAt]
                        exact norm_add_le _ _
                    _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (truncate ψ R hR) x‖ +
                        ‖x‖ ^ k * ‖iteratedFDeriv ℝ m ψ x‖ := congrArg
                        (fun z => ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (truncate ψ R hR) x‖ + z)
                        (by change ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (-(ψ : Space → ℂ)) x‖ = _; rw [iteratedFDeriv_neg_apply, norm_neg])
                    _ ≤ productTailBound ψ k m / R + SchwartzMap.seminorm ℂ (k + 1) m ψ / R :=
                      add_le_add ((fun ψ {R : ℝ}
                    hR (hA : 1 ≤ R) (k m : ℕ) {x : Space} (hx : R ≤ ‖x‖) ↦ show ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (truncate ψ R hR) x‖ ≤
                      productTailBound ψ k m / R by
                          change ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y => cutoff R y • ψ y) x‖ ≤ _
                          calc
                            _ ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (m + 1),
                                (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoff R) x‖ *
                                  ‖iteratedFDeriv ℝ (m - i) ψ x‖ :=
                              mul_le_mul_of_nonneg_left
                                (norm_iteratedFDeriv_smul_le (n := m) (cutoff_smooth R) (ψ.smooth ⊤) x
                                  (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)))
                                (by positivity)
                            _ = ∑ i ∈ Finset.range (m + 1),
                                ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoff R) x‖) *
                                  (‖x‖ ^ k * ‖iteratedFDeriv ℝ (m - i) ψ x‖) := by
                              rw [mul_sum]
                              apply sum_congr rfl
                              intro i hi
                              ring
                            _ ≤ ∑ i ∈ Finset.range (m + 1),
                                ((m.choose i : ℝ) * derivativeConstant i) *
                                  (SchwartzMap.seminorm ℂ (k + 1) (m - i) ψ / R) := by
                              apply sum_le_sum
                              intro i hi
                              exact mul_le_mul (mul_le_mul_of_nonneg_left (uniform_cutoff_derivative_bound hR hA i x)
                                  (by positivity) : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoff R) x‖ ≤
                                  (m.choose i : ℝ) * derivativeConstant i) (weighted_tail_le ψ hR k (m - i) hx) (by positivity)
                                (mul_nonneg (Nat.cast_nonneg _) (derivativeConstant_pos i).le)
                            _ = productTailBound ψ k m / R := by
                              simp [productTailBound, sum_div]
                              apply sum_congr rfl
                              intro i hi
                              ring) ψ hR hA k m hx')
                        (weighted_tail_le ψ hR k m hx')
                    _ = errorTailBound ψ k m / R := by rw [errorTailBound, add_div]) ψ hR hA k m) ψ hR hA k m).trans_lt ?_
        apply (div_lt_iff₀ hR).2
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simpa [mul_comm] using (div_lt_iff₀ hε).1 (show errorTailBound ψ k m / ε < (n : ℝ) + 1 by linarith)) ψ)
  rw [(funext fun n => hzero _ ((fun ψ n ↦ (((fun ψ R hR ↦ show HasCompactSupport (truncate ψ R hR : Space → ℂ) by
      change HasCompactSupport (fun x => cutoff R x • ψ x)
      exact (cutoff_hasCompactSupport hR).smul_right) ψ _ _) : HasCompactSupport (approximate ψ n : Space → ℂ))) ψ n) : (fun n => F (approximate ψ n)) = (fun _ => (0 : ℂ)))] at hB
  exact tendsto_nhds_unique hB tendsto_const_nhds

end NavierStokesR3.SchwartzCompactApproximation
