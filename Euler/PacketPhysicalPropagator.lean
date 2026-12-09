module

public import Euler.PacketPhysicalStage
public import Euler.PacketTangentNorm
public import Euler.PacketControlledPropagator
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
The arbitrary physical tangent propagator has polynomial loss relative to
the actual primary scalar profile.  All scaled coefficients and tangency
properties are derived from the physical ODEs and parent decomposition.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketStage EulerPacketPerturbation InnerProductSpace ContinuousLinearMap

theorem physical_tangent_propagator
    {B B₁ M E : ℝ → Space →L[ℝ] Space} {m v r w}
    {c s₀ t₀ a ε σ Θ T G d} {S}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0)
    (hsmall : 8000000*(16*(ε*Θ*(4*G)^2+d))*Θ^21 ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hMc : ContinuousOn M S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t)+
      (2*⟪m t,(B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t)
    (hrd : ∀ t ∈ S, HasDerivWithinAt r (-(M t).adjoint (r t)) S t)
    (hwd : ∀ t ∈ S, HasDerivWithinAt w (-(M t) (w t)+
      (2*⟪r t,(M t) (w t)⟫_ℝ/‖r t‖^2) • r t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t,v t⟫_ℝ = 0) (hrw0 : ⟪r t₀,w t₀⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G^2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hparent : ∀ t ∈ S, M t = B t+
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t))+E t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a*σ^2)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a/ε^2)
    (hrInitial : norm3 (scaledRay m v r s₀ t₀ a ε 0 0) (scaledRay m v r s₀ t₀ a ε 0 1)
      (scaledRay m v r s₀ t₀ a ε 0 2-1) ≤ 16*(ε*Θ*(4*G)^2+d))
    {Z Z₁ : ℝ → ℝ}
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    ContinuousOn Z (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 < Z t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖w (physicalTime t₀ a ε t)‖ ≤
          (560*Θ^10/ε)*(Z t/Z s)*‖w (physicalTime t₀ a ε s)‖ := by
  let e := 16*(ε*Θ*(4*G)^2+d)
  let Rp := scaledRay m v r s₀ t₀ a ε
  let Vp := scaledVelocity m v w t₀ a ε
  let Mf := rescaledFrame M m v t₀ a ε
  let Bf := rescaledFrame B m v t₀ a ε
  let Rmat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ => scaledRayEntry a ε (Mf τ) (frameSkew (Bf τ))
  let Amat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ => scaledVelocityEntry a ε (Mf τ)
  let Cmat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ =>
    scaledVelocityEntry a ε (fun i j => Mf τ i j+frameSkew (Bf τ) i j)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hΘ0 : 0 ≤ Θ := by linarith
  change 8000000*e*Θ^21 ≤ 1 at hsmall
  have hJ : e ≤ 1 := by linarith only [hsmall, (show e ≤ e*Θ^21 by simpa [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^21) he), he]
  have hU : e*Θ^5 ≤ e*Θ^21 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 21)) he
  have ha0 : 0 < a := by linarith
  have hσsq : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hD := physical_matrix_errors ha hε hΘ hG hd hJ hmap hBd hmd hvd hm0 hv0 hmv
    hB hB₁ hE hparent hb0 hk0 hh0
  have hO : Icc (0:ℝ) T ⊆ Icc 0 Θ := fun _ ht => ⟨ht.1, ht.2.trans hT⟩
  have hA : MapsTo (physicalTime t₀ a ε) (Icc 0 T) S := fun _ ht => hmap (hO ht)
  have hMf : ∀ i j, ContinuousOn (Mf · i j) (Icc 0 T) :=
    rescaledFrame_continuousOn B M hA hMc hmd hvd hm0 hv0 hmv
  have hSf := frameSkew_continuousOn (rescaledFrame_continuousOn B B hA (fun t ht => (hBd t ht).continuousWithinAt)
      hmd hvd hm0 hv0 hmv : ∀ i j, ContinuousOn (Bf · i j) (Icc 0 T))
  have hS : ∀ i j, ContinuousOn (Rmat · i j) (Icc 0 T) :=
    scaledRayEntry_continuousOn a ε hMf hSf
  have hK : ∀ i τ, τ ∈ Icc 0 T → HasDerivWithinAt (Rp · i)
      (∑ j, Rmat τ i j*Rp τ j) (Icc 0 T) τ := by
    intro i τ hτ
    have ht := hA hτ
    exact scaledRay_hasDerivWithinAt (B (physicalTime t₀ a ε τ)) (M (physicalTime t₀ a ε τ))
      (ne_of_gt ha0) (ne_of_gt hε) hs₀ hA (hmd _ ht) (hvd _ ht) (hrd _ ht)
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht) i
  have hP : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (Rp · 0)
      (Rmat τ 0 0*Rp τ 0+Rmat τ 0 1*Rp τ 1+Rmat τ 0 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa [Fin.sum_univ_three] using hK 0 τ hτ
  have hQ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (Rp · 1)
      (Rmat τ 1 0*Rp τ 0+Rmat τ 1 1*Rp τ 1+Rmat τ 1 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa [Fin.sum_univ_three] using hK 1 τ hτ
  have hN : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (Rp · 2)
      (Rmat τ 2 0*Rp τ 0+Rmat τ 2 1*Rp τ 1+Rmat τ 2 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa [Fin.sum_univ_three] using hK 2 τ hτ
  have hI : ∀ τ ∈ Icc 0 T, ∀ i j, |Rmat τ i j-idealRayEntry (σ^2) i j| ≤ 4*e :=
    fun τ hτ => (hD.2 τ (hO hτ)).1
  have hM := ray_closeness_within (sq_nonneg σ) hσsq hΘ hT0 hT
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he) (show 400*(4*e)*Θ^5 ≤ 1 by linarith only [hsmall, hU, mul_nonneg he (pow_nonneg hΘ0 5)]) hS hP hQ hN hI
    (hrInitial.trans (show e ≤ 4*e by linarith))
  have hC : ∀ τ ∈ Icc 0 T, r (physicalTime t₀ a ε τ) ≠ 0 := by
    intro τ hτ hV
    have hW : Rp τ 2 ≠ 0 := by linarith only [(hM τ hτ).2]
    apply hW
    simp [Rp, scaledRay, movingRay, hV, inner_zero_right, zero_div]
  have hR := rescaled_tangentPairing_zero M hA hrd hwd hC hrw0
  have hUV : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (Vp · 0)
        (velocityFirstRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1)) (Icc 0 T) τ ∧
      HasDerivWithinAt (Vp · 1)
        (velocitySecondRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1)) (Icc 0 T) τ := by
    intro τ hτ
    have ht := hA hτ
    exact scaledVelocity_firstTwo_hasDerivWithinAt (B (physicalTime t₀ a ε τ))
      (M (physicalTime t₀ a ε τ)) (ne_of_gt ha0) (ne_of_gt hε) hs₀ hA
      (hmd _ ht) (hvd _ ht) (hwd _ ht) (hm0 _ ht) (hv0 _ ht) (hmv _ ht)
      (hC τ hτ) (hR τ hτ) (show Rp τ 2 ≠ 0 by linarith only [(hM τ hτ).2])
  have hL := EulerPacketGrowth.equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  refine ⟨(fun τ hτ => (hZ τ hτ.1).continuousAt.continuousWithinAt),
    (fun τ hτ => hL τ hτ.1), ?_⟩
  intro s t hs hst ht
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hF := hA (⟨hs, hst.trans ht⟩ : s ∈ Icc 0 T)
  have hH := hA htT
  have hε1 : ε ≤ 1 := hD.1.trans hJ
  have hrt : norm3 (Rp t 0-σ^2*t^2) (Rp t 1+2*σ^2*t) (Rp t 2-1) ≤ 800*e*Θ^5 := by
    linarith only [(hM t htT).1]
  have htΘ : t ≤ Θ := ht.trans hT
  have hX : 0 ≤ Z t/Z s := div_nonneg (hL t htT.1).le (hL s hs).le
  calc
    _ ≤ 7*Θ^2*(|Vp t 0|+|Vp t 1|) := (physical_velocity_le_scaled_state m v r w hs₀ hε hε1
        (hm0 _ hH) (hv0 _ hH) (hmv _ hH) (hR t htT) hΘ (show 0 ≤ 800*e*Θ^5 by positivity) (show 800*e*Θ^5 ≤ 1/2 by linarith only [hsmall, hU, mul_nonneg he (pow_nonneg hΘ0 5)]) (show |σ^2*t^2| ≤ Θ^2 by
            rw [abs_of_nonneg (by positivity : 0 ≤ σ^2*t^2)]
            linarith only [mul_le_mul_of_nonneg_right hσsq (sq_nonneg t), ((sq_le_sq₀ htT.1 hΘ0).2 htΘ : t^2 ≤ Θ^2)]) (show |-2*σ^2*t| ≤ 2*Θ^2 by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg htT.1]
            norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
            linarith only [mul_le_mul_of_nonneg_right hσsq htT.1, htΘ, hΘ, sq_nonneg (Θ-1)]) (show |Rp t 0-σ^2*t^2| ≤ 800*e*Θ^5 by
            dsimp [norm3] at hrt
            linarith only [hrt, abs_nonneg (Rp t 1+2*σ^2*t), abs_nonneg (Rp t 2-1)]) (show |Rp t 1-(-2*σ^2*t)| ≤ 800*e*Θ^5 by
            rw [show Rp t 1-(-2*σ^2*t) = Rp t 1+2*σ^2*t by ring]
            dsimp [norm3] at hrt
            linarith only [hrt, abs_nonneg (Rp t 0-σ^2*t^2), abs_nonneg (Rp t 2-1)]) (show |Rp t 2-1| ≤ 800*e*Θ^5 by
            dsimp [norm3] at hrt
            linarith only [hrt, abs_nonneg (Rp t 0-σ^2*t^2), abs_nonneg (Rp t 1+2*σ^2*t)]))
    _ ≤ 7*Θ^2*(40*Θ^8*(Z t/Z s)*(|Vp s 0|+|Vp s 1|)) := (mul_le_mul_of_nonneg_left ((controlled_velocity_propagator_within hσ hσsmall hΘ hT0 hT he hε.le hD.1 hsmall
        hS (scaledVelocityEntry_continuousOn a ε hMf : ∀ i j, ContinuousOn (Amat · i j) (Icc 0 T)) (scaledVelocityEntry_continuousOn a ε (fun i j => (hMf i j).add (hSf i j)) : ∀ i j, ContinuousOn (Cmat · i j) (Icc 0 T)) hP hQ hN (fun τ hτ => (hUV τ hτ).1) (fun τ hτ => (hUV τ hτ).2)
        hI (fun τ hτ => (hD.2 τ (hO hτ)).2.1) (fun τ hτ => (hD.2 τ (hO hτ)).2.2)
        hrInitial hZ hfluxZ hZ0 hZ₁0) s t hs hst ht) (show 0 ≤ 7*Θ^2 by positivity))
    _ = 280*Θ^10*(Z t/Z s)*(|Vp s 0|+|Vp s 1|) := by ring
    _ ≤ 280*Θ^10*(Z t/Z s)*((2/ε)*‖w (physicalTime t₀ a ε s)‖) := (mul_le_mul_of_nonneg_left (scaled_pair_le_physical_norm m v w hε hε1 (hm0 _ hF) (hv0 _ hF) (hmv _ hF)) (show 0 ≤ 280*Θ^10*(Z t/Z s) by positivity))
    _ = _ := by ring

end EulerPacketMovingFrame
