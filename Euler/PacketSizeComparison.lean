module

public import Euler.PacketIdealSize
public import Euler.PacketActualFrameEstimates
public import Aesop.BuiltinRules
public import Batteries.Logic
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
open Real

@[expose] public section

/-! Uniform comparison between actual and ideal physical primary sizes. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketRay EulerPacketFrameStability EulerPacketFrameQuantitative
  InnerProductSpace

/-- The actual primary size lies between fixed multiples of its ideal
size under the same quantitative ray and relative-state estimates already
proved for propagation. -/
theorem physical_size_comparison_order40 m v r w
    {s₀ t₀ a ε τ Θ K e P₀ Q₀ r₀ Z}
    (hs₀ : 0 < s₀) (hε : 0 < ε)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e)
    (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hP₀ : |P₀| ≤ Θ^2) (hQ₀ : |Q₀| ≤ 2*Θ^2) (hr₀ : |r₀| ≤ 4) (hZ : 0 < Z)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0-P₀| ≤ 800*e*Θ^5)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1-Q₀| ≤ 800*e*Θ^5)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5)
    (hVrel : |scaledVelocity m v w t₀ a ε τ 1/Z-1| ≤ K*e*Θ^29)
    (hratio : |scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1-r₀| ≤ 10*(K*e*Θ^29)) :
    s₀*sqrt (1+P₀^2)*Z/4 ≤ ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ ∧
      ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ ≤ 8*s₀*sqrt (1+P₀^2)*Z := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  let ρ := 800*e*Θ^5
  let η := K*e*Θ^29
  let A := K*e*Θ^40
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA : 1000000*A ≤ 1 := by simpa [A, mul_assoc] using hsmall
  have hp (n : ℕ) (hn : n ≤ 40) : e*Θ^n ≤ A := scaled_power_le hΘ hK he hn
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ : ρ ≤ 1/2 := by
    have hh := hp 5 (by decide)
    dsimp [ρ]
    linarith only [hh, hA]
  have hη : η ≤ 1/2 := by
    linarith only [(show η ≤ A by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 29 ≤ 40))
          (mul_nonneg (show 0 ≤ K by linarith) he)), hA]
  have hε4 : ε^2*Θ^4 ≤ A :=
    (mul_le_mul_of_nonneg_right (show ε^2 ≤ e by nlinarith only [hε, (hεe.trans (show e ≤ 1 by have hh := hp 0 (by decide); norm_num at hh; linarith only [hh, hA]) : ε ≤ 1), hεe]) (pow_nonneg (show 0 ≤ Θ by linarith) 4)).trans (hp 4 (by decide))
  have hB : |V 1-Z| ≤ Z/2 := by
    have hI : |V 1/Z-1| ≤ 1/2 := hVrel.trans hη
    rw [(show V 1/Z-1 = (V 1-Z)/Z by field_simp), abs_div, abs_of_pos hZ] at hI
    nlinarith only [((div_le_iff₀ hZ).1 hI)]
  have hVp : 0 < V 1 := by have hh := (abs_le.1 hB).1; linarith only [hh, hZ]
  obtain ⟨hJ, _, hF, _⟩ := third_ratio_error hΘ hρ0 hρ (show 0 ≤ η by dsimp [η]; positivity) hη hP₀ hQ₀ hP hQ hN hr₀ hratio
  rw [← (thirdRatio_from_pairing R V (show R 2 ≠ 0 by
      have hh := (abs_le.1 hN).1
      change -ρ ≤ R 2-1 at hh
      linarith only [hh, hρ]) (ne_of_gt hVp) (scaled_pairing_zero m v r w (ne_of_gt hs₀) (ne_of_gt hε) hm hv hmv hrw))] at hF
  have hE := velocity_direction_norm_bound (ε := ε) hΘ hJ hF
  have hC : velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1) ≤ 2 := by
    linarith only [hE.2, hε4, hA]
  obtain ⟨_, _, _, _, _, _, hDD⟩ := ray_geometric_bounds (ε := ε) (U := V 0/V 1) (V := 1)
    hΘ hρ0 hρ hP₀ hQ₀ hP hQ hN
  rw [(physical_primary_size m v r w hs₀ (ne_of_gt hε) hm hv hmv hVp)]
  exact ((fun {s₀ D D₀ E V Z : ℝ}
        (hs₀ : 0 ≤ s₀) (hD₀ : 1 ≤ D₀) (hD : |D-D₀| ≤ 1/2)
        (hL : 1 ≤ E) (hC : E ≤ 2) (hZ : 0 < Z) (hV : |V-Z| ≤ Z/2) ↦ show s₀*sqrt D₀*Z/4 ≤ s₀*sqrt D*V*sqrt E ∧
          s₀*sqrt D*V*sqrt E ≤ 8*s₀*sqrt D₀*Z by
        have hd := abs_le.1 hD
        have hv := abs_le.1 hV
        have hG : Z/2 ≤ V := by linarith only [hv.1]
        have hVp : 0 ≤ V := by linarith only [hG, hZ]
        have hH := mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (show sqrt D₀/2 ≤ sqrt D by
              linarith only [(sqrt_le_iff.2
                  ⟨by positivity, by linarith only [sq_sqrt (show 0 < D by linarith only [hd.1, hD₀]).le, hd.1, hD₀]⟩ : sqrt D₀ ≤ 2*sqrt D)]) hs₀) hG (by positivity) (by positivity))
          (one_le_sqrt.2 hL : 1 ≤ sqrt E) (by norm_num : (0:ℝ) ≤ 1) (by positivity)
        constructor <;> linarith only [hH, (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_iff.2
                ⟨by positivity, by linarith only [sq_sqrt (show 0 ≤ D₀ by linarith only [hD₀]), hd.2, hD₀]⟩ : sqrt D ≤ 2*sqrt D₀) hs₀) (show V ≤ 2*Z by linarith only [hv.2, hZ]) hVp (by positivity))
            (sqrt_le_iff.2 ⟨by norm_num, by linarith only [hC]⟩ : sqrt E ≤ 2) (sqrt_nonneg E) (by positivity))]) hs₀.le (show 1 ≤ 1+P₀^2 by linarith [sq_nonneg P₀])
      (show |rayDenominator ε (R 0) (R 1) (R 2)-(1+P₀^2)| ≤ 1/2 by
          dsimp [ρ] at hDD
          linarith only [hDD, (hp 7 (by decide)), hε4, hA]) hE.1 hC hZ hB)

end EulerPacketMovingFrame
