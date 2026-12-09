module

public import Euler.PacketTargetAmplification
public import Euler.PacketHorizonSize
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! Bounds for the actual source choice of the packet amplitude. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketGrowth

def primaryAmplitude (δ hchild : ℝ) (r w : ℝ → Space) (t : ℝ) : ℝ :=
  δ*hchild/(‖r t‖*‖w t‖)

theorem primaryAmplitude_nonneg δ hchild r w t
    (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) : 0 ≤ primaryAmplitude δ hchild r w t := by
  unfold primaryAmplitude
  positivity

theorem primaryAmplitude_target_identity δ hchild r w t
    (ht : 0 < ‖r t‖*‖w t‖) :
    primaryAmplitude δ hchild r w t*(‖r t‖*‖w t‖) = δ*hchild := by
  unfold primaryAmplitude
  exact div_mul_cancel₀ _ (ne_of_gt ht)

theorem primaryAmplitude_exponential_bound r w
    {δ hchild s₀ Θ x t} (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) (hs₀ : 0 < s₀) (hΘ : 0 < Θ)
    (hgrowth : s₀*exp x ≤ 4*Θ*(‖r t‖*‖w t‖)) :
    primaryAmplitude δ hchild r w t ≤ (4*Θ*δ*hchild/s₀)*exp (-x) := by
  simpa [primaryAmplitude, mul_assoc] using ((ratio_bound_from_target_growth hs₀ hΘ (mul_nonneg hδ hh) le_rfl hgrowth).2)

/-- The profile-weighted amplitude is bounded uniformly on the full
forward horizon, including before scaled time one. -/
theorem primaryAmplitude_profile_bound r w
    {δ hchild s₀ σ T H targetTime} {Z Z₁ : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) (hs₀ : 0 < s₀)
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT : 1 ≤ T) (hshort : H-T ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hlower : s₀*idealPrimarySize σ Z T/4 ≤ ‖r targetTime‖*‖w targetTime‖) :
    ∀ τ ∈ Icc 0 H, primaryAmplitude δ hchild r w targetTime*Z τ ≤ 8*exp 6*δ*hchild/s₀ := by
  let A := primaryAmplitude δ hchild r w targetTime
  have hA : 0 ≤ A := primaryAmplitude_nonneg δ hchild r w targetTime hδ hh
  have hB := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  intro τ hτ
  apply (le_div_iff₀ hs₀).2
  change A*Z τ*s₀ ≤ 8*exp 6*δ*hchild
  linarith only [(mul_le_mul_of_nonneg_left ((show Z τ ≤ idealPrimarySize σ Z τ by
      have hb := mul_le_mul_of_nonneg_right (one_le_sqrt.2 (by linarith [sq_nonneg (σ^2*τ^2)]) : 1 ≤ sqrt (1+(σ^2*τ^2)^2)) (hB τ hτ.1).le
      simpa [one_mul, idealPrimarySize] using hb).trans (equation30_horizon_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hT hshort hτ.1 hτ.2)) (mul_nonneg hs₀.le hA)), (mul_le_mul_of_nonneg_left (show s₀*A*idealPrimarySize σ Z T ≤ 4*δ*hchild by
          have hb := mul_le_mul_of_nonneg_left hlower hA
          rw [(primaryAmplitude_target_identity δ hchild r w targetTime (lt_of_lt_of_le (div_pos (mul_pos hs₀ (mul_pos (sqrt_pos.2 (by positivity)) (hB T (show 0 ≤ T by linarith only [hT])) : 0 < idealPrimarySize σ Z T)) (by norm_num)) hlower : 0 < ‖r targetTime‖*‖w targetTime‖) : A*(‖r targetTime‖*‖w targetTime‖) = δ*hchild)] at hb
          linarith only [hb]) (show 0 ≤ 2*exp (6:ℝ) by positivity))]

end EulerPacketMovingFrame
