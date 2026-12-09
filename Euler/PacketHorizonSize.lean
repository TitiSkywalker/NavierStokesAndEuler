module

public import Euler.PacketBeforeTargetSize
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
The primary size remains controlled on the short interval after target.
The actual scalar ODE gives the needed uniform logarithmic growth bound;
there is no separate post-target growth hypothesis.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketGrowth EulerPacketFrameStability InnerProductSpace

theorem equation30_horizon_size_comparison {σ T H τ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ x, 0 ≤ x → HasDerivAt Z (Z₁ x) x)
    (hfluxZ : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*Z₁ u)
      (2*(1-σ^2*(σ^2*x^2))*Z x) x)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) (hT : 1 ≤ T) (hshort : H-T ≤ 1)
    (hτ : 0 ≤ τ) (hτH : τ ≤ H) :
    idealPrimarySize σ Z τ ≤ 2*exp 6*idealPrimarySize σ Z T := by
  by_cases hF : τ ≤ T
  · have hD := equation30_ideal_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hτ hF
    have hG : 0 ≤ idealPrimarySize σ Z T := mul_nonneg (sqrt_nonneg _)
      (equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 T (by linarith only [hT])).le
    linarith only [hD, (mul_le_mul_of_nonneg_right (one_le_exp_iff.2 (by norm_num) : 1 ≤ exp (6:ℝ)) hG)]
  · exact (fun {σ s t : ℝ} {Z Z₁ : ℝ → ℝ}
      (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
      (hZ : ∀ x, 0 ≤ x → HasDerivAt Z (Z₁ x) x)
      (hfluxZ : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*Z₁ u)
        (2*(1-σ^2*(σ^2*x^2))*Z x) x)
      (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t-s ≤ 1) ↦ show idealPrimarySize σ Z t ≤ 2*exp 6*idealPrimarySize σ Z s by
      let W : ℝ → ℝ := fun x => (1+σ^2*x^2)*Z x
      let W₁ : ℝ → ℝ := fun x => (2*σ^2*x)*Z x+(1+σ^2*x^2)*Z₁ x
      have hB := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
      have hW (x : ℝ) (hx : 0 ≤ x) : HasDerivAt W (W₁ x) x := by
        convert! (((((hasDerivAt_id x).pow 2).const_mul (σ^2)).const_add 1).mul (hZ x hx)) using 1
        dsimp
        ring
      have hA (x : ℝ) (hx : 0 ≤ x) : 0 < W x := mul_pos (by positivity) (hB x hx)
      have hs0 : 0 ≤ s := by linarith only [hs]
      have ht0 : 0 ≤ t := hs0.trans hst
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le (fun x hx =>
          (hW x (by linarith only [hs, hx.1])).continuousAt.continuousWithinAt : ContinuousOn W (Icc s t)) (fun x hx => (hW x (by linarith only [hs, hx.1])).hasDerivWithinAt : ∀ x ∈ Ico s t, HasDerivWithinAt W (W₁ x) (Ici x) x)
        (show ‖W s‖ ≤ W s by rw [norm_eq_abs, abs_of_pos (hA s hs0)]) (show ∀ x ∈ Ico s t, ‖W₁ x‖ ≤ 6*‖W x‖+0 by
            intro x hx
            have hx1 : 1 ≤ x := hs.trans hx.1
            simpa [norm_eq_abs, abs_of_pos (hA x (by linarith only [hx1])), add_zero]
              using (fun x hx ↦ show |W₁ x| ≤ 6*W x by
                  have hE := equation30_primary_logderivative_bound hσ hσsmall hZ hfluxZ hZ0 hZ₁0 x hx
                  have hzx := hB x (show 0 ≤ x by linarith only [hx])
                  rw [abs_div, abs_of_pos hzx, div_le_iff₀ hzx] at hE
                  have ht := abs_add_le ((2*σ^2*x)*Z x) ((1+σ^2*x^2)*Z₁ x)
                  rw [abs_of_nonneg (by positivity : 0 ≤ (2*σ^2*x)*Z x), abs_mul,
                    abs_of_pos (by positivity : 0 < 1+σ^2*x^2)] at ht
                  dsimp [W]
                  linarith only [ht, (mul_le_mul_of_nonneg_left hE (show 0 ≤ 1+σ^2*x^2 by positivity)), (mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith only [hx]) (show 0 ≤ 2*σ^2*Z x by positivity)), hzx]) x hx1) t ⟨hst, le_rfl⟩
      rw [gronwallBound_ε0, norm_eq_abs, abs_of_pos (hA t ht0)] at hg
      have hC : W t ≤ W s*exp 6 := hg.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith only [hshort]) : exp (6*(t-s)) ≤ exp 6) (hA s hs0).le)
      dsimp [W] at hC
      dsimp [idealPrimarySize]
      linarith only [(mul_le_mul_of_nonneg_right ((quadratic_weight_sqrt (show 0 ≤ σ^2*t^2 by positivity)).1) (hB t ht0).le), hC, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((quadratic_weight_sqrt (show 0 ≤ σ^2*s^2 by positivity)).2) (hB s hs0).le) (exp_pos (6:ℝ)).le)]) hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hT
      (le_of_not_ge hF) (by linarith only [hshort, hτH])

theorem physical_horizon_size_bound {α : Type*} center
    (m v r w : α → ℝ → Space) {s₀ t₀ a ε T H Θ K e σ} {Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hT : 1 ≤ T) (hTH : T ≤ H) (hHΘ : H ≤ Θ) (hshort : H-T ≤ 1)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e)
    (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hm : ∀ ξ τ, τ ∈ Icc 1 H → m ξ (physicalTime t₀ a ε τ) ≠ 0)
    (hv : ∀ ξ τ, τ ∈ Icc 1 H → v ξ (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ∀ ξ τ, τ ∈ Icc 1 H →
      ⟪m ξ (physicalTime t₀ a ε τ), v ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ∀ ξ τ, τ ∈ Icc 1 H →
      ⟪r ξ (physicalTime t₀ a ε τ), w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ 800*e*Θ^5)
    (hQ : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ 800*e*Θ^5)
    (hN : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5)
    (hVrel : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 1/Z τ-1| ≤ K*e*Θ^29)
    (hratio : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 0/scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 1+Z₁ τ/Z τ|
        ≤ 10*(K*e*Θ^29)) :
    ∀ ξ τ, τ ∈ Icc 1 H →
      ‖r ξ (physicalTime t₀ a ε τ)‖*‖w ξ (physicalTime t₀ a ε τ)‖ ≤
        64*exp 6*(‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖) := by
  have hA (ξ : α) (τ : ℝ) (hτ : τ ∈ Icc 1 H) :=
    physical_ideal_size_comparison_order40 (m ξ) (v ξ) (r ξ) (w ξ) hs₀ hε hσ hσsmall
      (hm ξ τ hτ) (hv ξ τ hτ) (hmv ξ τ hτ) (hrw ξ τ hτ)
      hΘ hK he hεe hsmall hτ.1 (hτ.2.trans hHΘ) hZ hfluxZ hZ0 hZ₁0
      (hP ξ τ hτ) (hQ ξ τ hτ) (hN ξ τ hτ) (hVrel ξ τ hτ) (hratio ξ τ hτ)
  intro ξ τ hτ
  linarith only [(mul_le_mul_of_nonneg_left ((hA center T ⟨hT, hTH⟩).1) (exp_pos (6:ℝ)).le), ((hA ξ τ hτ).2), (mul_le_mul_of_nonneg_left (equation30_horizon_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hT hshort
      (by linarith only [hτ.1] : 0 ≤ τ) hτ.2) hs₀.le)]

end EulerPacketMovingFrame
