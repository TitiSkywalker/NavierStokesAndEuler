module

public import Euler.EulerProof
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Real

@[expose] public section

/-!
Uniform comparison of ideal primary sizes before target.  This follows
from the actual scalar equation's prefix and weighted monotonicity.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketGrowth

def idealPrimarySize (σ : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  sqrt (1+(σ^2*t^2)^2)*Z t

theorem quadratic_weight_sqrt {p} (hp : 0 ≤ p) :
    sqrt (1+p^2) ≤ 1+p ∧ 1+p ≤ 2*sqrt (1+p^2) := by
  constructor
  · exact sqrt_le_iff.2 ⟨by positivity, by linarith only [hp]⟩
  · have h1 : 1 ≤ sqrt (1+p^2) := one_le_sqrt.2 (by linarith [sq_nonneg p])
    linarith only [h1, (le_sqrt_of_sq_le (by linarith) : p ≤ sqrt (1+p^2))]

theorem equation30_polynomial_size_monotone {σ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    MonotoneOn (fun t => (1+σ^2*t^2)*Z t) (Ici 0) := by
  have hA := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hB : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1/σ → (1+σ^2*s^2)*Z s ≤ (1+σ^2*t^2)*Z t := by
    intro s t hs hst ht
    have ht0 := hs.trans hst
    exact (mul_le_mul_of_nonneg_left ((equation30_prefix_monotone hσ hσsmall hZ hfluxZ hZ0 hZ₁0) ⟨hs, hst.trans ht⟩ ⟨ht0, ht⟩ hst) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (show 1+σ^2*s^2 ≤ 1+σ^2*t^2 by linarith only [mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs ht0).2 hst : s^2 ≤ t^2) (sq_nonneg σ)]) (hA t ht0).le)
  have hD : ∀ s t, 1/σ ≤ s → s ≤ t → (1+σ^2*s^2)*Z s ≤ (1+σ^2*t^2)*Z t := by
    intro s t hs hst
    have hs0 := (show 0 < 1/σ by positivity).trans_le hs
    have ht := hs.trans hst
    have hss : 1 ≤ σ*s := by have hh := (div_le_iff₀ hσ).1 hs; linarith only [hh]
    apply (mul_le_mul_iff_right₀ hs0).1
    linarith only [(mul_le_mul_of_nonneg_left ((equation30_weighted_monotone hσ hσsmall hZ hfluxZ hZ0 hZ₁0) hs ht hst) (show 0 ≤ 1+σ^2*s^2 by positivity)), (mul_le_mul_of_nonneg_right (show t*(1+σ^2*s^2) ≤ s*(1+σ^2*t^2) by linarith only [(mul_nonneg (sub_nonneg.2 hst) (by linarith only [(show 1 ≤ (σ*s)*(σ*t) by simpa [one_mul] using mul_le_mul hss (show 1 ≤ σ*t by have hh := (div_le_iff₀ hσ).1 ht; linarith only [hh]) zero_le_one (le_trans zero_le_one hss))]) : 0 ≤ (t-s)*(σ^2*s*t-1))]) (hA t (hs0.le.trans hst)).le)]
  intro s hs t _ht hst
  by_cases hC : t ≤ 1/σ
  · exact hB s t hs hst hC
  · grind [le_of_not_ge, le_rfl]

/-- The ideal physical primary size is bounded by twice its later size,
uniformly in the initial nonnegative scalar slope. -/
theorem equation30_ideal_size_comparison {σ s t} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) (hs : 0 ≤ s) (hst : s ≤ t) :
    idealPrimarySize σ Z s ≤ 2*idealPrimarySize σ Z t := by
  have hA := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  unfold idealPrimarySize
  linarith only [(mul_le_mul_of_nonneg_right ((quadratic_weight_sqrt (show 0 ≤ σ^2*s^2 by positivity)).1) (hA s hs).le), (equation30_polynomial_size_monotone hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hs (hs.trans hst) hst), (mul_le_mul_of_nonneg_right ((quadratic_weight_sqrt (show 0 ≤ σ^2*t^2 by positivity)).2) (hA t (hs.trans hst)).le)]

end EulerPacketMovingFrame
