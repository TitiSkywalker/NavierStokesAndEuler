module

public import Euler.PacketPhysicalNormBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
Actual target amplification and the resulting exponential gain for
bounded history sizes and the packet amplitude chosen at target.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketGrowth InnerProductSpace

theorem equation30_target_exp_le {σ T Θ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hTtarget : 1/σ ≤ T) (hTΘ : T ≤ Θ)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    exp (1/(4*σ)) ≤ Θ*Z T := by
  have hC : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hA := equation30_endpoint_exponential (sq_pos_of_pos hσ)
    (by nlinarith only [hσ, hσsmall] : σ^2 ≤ 1/16)
    (fun t ht => hZ t ht.1) (fun t ht => hfluxZ t ht.1) hZ0 hZ₁0
  rw [sqrt_sq hσ.le] at hA
  have hB := equation30_post_inversion_lower hσ hσsmall hZ hfluxZ hZ0 hZ₁0 (σ*T) (show 1 ≤ σ*T by
      linarith only [((div_le_iff₀ hσ).1 hTtarget)])
  rw [mul_div_cancel_left₀ T (ne_of_gt hσ)] at hB
  exact (show exp (1/(4*σ)) ≤ (σ*T)*Z T by
      have hh := (div_le_iff₀ (show 0 < σ*T by positivity)).1 hB.1
      linarith only [hA, hh]).trans (mul_le_mul_of_nonneg_right (show σ*T ≤ Θ by
      linarith only [(mul_le_mul_of_nonneg_right (show σ ≤ 1 by linarith only [hσsmall]) hC.le), hTΘ]) hB.2.le)

theorem physical_target_exponential_lower m v r w
    {s₀ t₀ a ε σ T Θ} {Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : ε ≠ 0) (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hTtarget : 1/σ ≤ T) (hTΘ : T ≤ Θ)
    (hm : m (physicalTime t₀ a ε T) ≠ 0) (hv : v (physicalTime t₀ a ε T) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε T),v (physicalTime t₀ a ε T)⟫_ℝ = 0)
    (hN : 1/2 ≤ scaledRay m v r s₀ t₀ a ε T 2)
    (hV : |scaledVelocity m v w t₀ a ε T 1/Z T-1| ≤ 1/2)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    0 < ‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖ ∧
      s₀*exp (1/(4*σ)) ≤ 4*Θ*(‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖) := by
  have hC : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hΘpos : 0 < Θ := hC.trans_le hTΘ
  have hD := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 T hC.le
  have hA : Z T/2 ≤ scaledVelocity m v w t₀ a ε T 1 := by
    linarith only [((le_div_iff₀ hD).1 (show 1/2 ≤ scaledVelocity m v w t₀ a ε T 1/Z T by linarith only [((abs_le.1 hV).1)]))]
  have hF : 0 < scaledVelocity m v w t₀ a ε T 1 := by linarith only [hA, hD]
  have hE := physical_size_ge_second m v r w hs₀ hε hm hv hmv hN hF.le
  have hB : 0 < ‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖ :=
    lt_of_lt_of_le (by positivity) hE
  exact ⟨hB, by linarith only [(mul_le_mul_of_nonneg_left (equation30_target_exp_le hσ hσsmall hTtarget hTΘ hZ hfluxZ hZ0 hZ₁0) hs₀.le), (mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*s₀*Θ by positivity)), (mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*Θ by positivity))]⟩

/-- A bounded physical history size, or the numerator used to choose a
packet amplitude, gains the actual target's exponential factor. -/
theorem ratio_bound_from_target_growth {s₀ Θ x target value bound}
    (hs₀ : 0 < s₀) (hΘ : 0 < Θ) (hbound : 0 ≤ bound) (hvalue : value ≤ bound)
    (hgrowth : s₀*exp x ≤ 4*Θ*target) :
    0 < target ∧ value/target ≤ (4*Θ*bound/s₀)*exp (-x) := by
  have hA : 0 < target := by
    by_contra hn
    linarith only [(mul_pos hs₀ (exp_pos x) : 0 < s₀*exp x), hgrowth, (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hn : target ≤ 0) : 4*Θ*target ≤ 0)]
  exact ⟨hA, (div_le_iff₀ hA).2 (hvalue.trans (show bound ≤ ((4*Θ*bound/s₀)*exp (-x))*target by
      calc
        bound = (bound/s₀)*s₀ := by field_simp
        _ ≤ (bound/s₀)*(4*Θ*target*exp (-x)) :=
          mul_le_mul_of_nonneg_left (show s₀ ≤ 4*Θ*target*exp (-x) by simpa [mul_assoc, (show exp x*exp (-x) = 1 by rw [← exp_add]; simp), mul_one] using (mul_le_mul_of_nonneg_right hgrowth (exp_pos (-x)).le)) (div_nonneg hbound hs₀.le)
        _ = _ := by ring))⟩

end EulerPacketMovingFrame
