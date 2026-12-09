module

public import Euler.PacketNeighborControlled
public import Euler.PacketPhysicalStage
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
Actual neighboring physical primaries satisfy the amplification estimate
with their genuine initial discrepancy.  The source moving frame is the
center frame.  Its neighboring matrix perturbation is part of the actual
parent error; all scaled coefficient and ray bounds are derived here.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketStage EulerPacketPerturbation InnerProductSpace ContinuousLinearMap

theorem physical_neighbor_stage_references
    {B B₁ M E : ℝ → Space →L[ℝ] Space} {m v r w}
    {c s₀ t₀ a ε σ Θ T G d lam} {S}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0) (hlam : 0 ≤ lam)
    (hsmall : 1000000*neighborStabilityConstant*(16*(ε*Θ*(4*G)^2+d))*Θ^40 ≤ 1)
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
    (hvelocityInitial : |scaledVelocity m v w t₀ a ε 0 1-1|+
      |scaledVelocity m v w t₀ a ε 0 0+lam| ≤ 16*(ε*Θ*(4*G)^2+d)) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    let U := fun τ => scaledVelocity m v w t₀ a ε τ 0
    let V := fun τ => scaledVelocity m v w t₀ a ε τ 1
    (∀ τ ∈ Icc 0 T,
      norm3 (scaledRay m v r s₀ t₀ a ε τ 0-σ^2*τ^2)
        (scaledRay m v r s₀ t₀ a ε τ 1+2*σ^2*τ)
        (scaledRay m v r s₀ t₀ a ε τ 2-1) ≤ 800*e*Θ^5 ∧
      1/2 ≤ scaledRay m v r s₀ t₀ a ε τ 2 ∧
      ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0) ∧
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
        (2*(1-σ^2*(σ^2*t^2))*F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
        (2*(1-σ^2*(σ^2*t^2))*Z t) t) ∧
      (∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤ 400000000*e*Θ^29*(1+lam)*F t) ∧
      (∀ t ∈ Icc 1 T, 0 < V t ∧ |V t/Z t-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |U t/V t+Z₁ t/Z t| ≤ 10*(neighborStabilityConstant*e*Θ^29)) := by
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
  have hK : 1000000*e*Θ^40 ≤ 1 := by
    change 1000000*neighborStabilityConstant*e*Θ^40 ≤ 1 at hsmall
    linarith only [hsmall, (mul_nonneg (sub_nonneg.2 (le_trans (by norm_num) neighborStabilityConstant_ge : 1 ≤ neighborStabilityConstant)) (mul_nonneg he (pow_nonneg hΘ0 40)))]
  have ha0 : 0 < a := by linarith
  have hI := physical_matrix_errors ha hε hΘ hG hd (show e ≤ 1 by linarith only [hK, (show e ≤ e*Θ^40 by simpa [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^40) he), he]) hmap hBd hmd hvd hm0 hv0 hmv
    hB hB₁ hE hparent hb0 hk0 hh0
  have hJ : Icc (0:ℝ) T ⊆ Icc 0 Θ := fun _ ht => ⟨ht.1, ht.2.trans hT⟩
  have hA : MapsTo (physicalTime t₀ a ε) (Icc 0 T) S := fun _ ht => hmap (hJ ht)
  have hMf : ∀ i j, ContinuousOn (Mf · i j) (Icc 0 T) :=
    rescaledFrame_continuousOn B M hA hMc hmd hvd hm0 hv0 hmv
  have hSf := frameSkew_continuousOn (rescaledFrame_continuousOn B B hA (fun t ht => (hBd t ht).continuousWithinAt)
      hmd hvd hm0 hv0 hmv : ∀ i j, ContinuousOn (Bf · i j) (Icc 0 T))
  have hM : ∀ i j, ContinuousOn (Rmat · i j) (Icc 0 T) :=
    scaledRayEntry_continuousOn a ε hMf hSf
  have hH : ∀ i τ, τ ∈ Icc 0 T → HasDerivWithinAt (Rp · i)
      (∑ j, Rmat τ i j*Rp τ j) (Icc 0 T) τ := by
    intro i τ hτ
    have ht := hA hτ
    exact scaledRay_hasDerivWithinAt (B (physicalTime t₀ a ε τ)) (M (physicalTime t₀ a ε τ))
      (ne_of_gt ha0) (ne_of_gt hε) hs₀ hA (hmd _ ht) (hvd _ ht) (hrd _ ht)
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht) i
  have hP : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (Rp · 0)
      (Rmat τ 0 0*Rp τ 0+Rmat τ 0 1*Rp τ 1+Rmat τ 0 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa [Fin.sum_univ_three] using hH 0 τ hτ
  have hQ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (Rp · 1)
      (Rmat τ 1 0*Rp τ 0+Rmat τ 1 1*Rp τ 1+Rmat τ 1 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa [Fin.sum_univ_three] using hH 1 τ hτ
  have hN : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (Rp · 2)
      (Rmat τ 2 0*Rp τ 0+Rmat τ 2 1*Rp τ 1+Rmat τ 2 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa [Fin.sum_univ_three] using hH 2 τ hτ
  have hF : ∀ τ ∈ Icc 0 T, ∀ i j, |Rmat τ i j-idealRayEntry (σ^2) i j| ≤ 4*e :=
    fun τ hτ => (hI.2 τ (hJ hτ)).1
  have hD := ray_closeness_within (sq_nonneg σ) (show σ^2 ≤ 1 by nlinarith only [hσ, hσsmall]) hΘ hT0 hT
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he) (show 400*(4*e)*Θ^5 ≤ 1 by linarith only [hK, (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 40)) he : e*Θ^5 ≤ e*Θ^40), mul_nonneg he (pow_nonneg hΘ0 5)]) hM hP hQ hN hF
    (hrInitial.trans (show e ≤ 4*e by linarith))
  have hC : ∀ τ ∈ Icc 0 T, r (physicalTime t₀ a ε τ) ≠ 0 := by
    intro τ hτ hO
    have hR : Rp τ 2 ≠ 0 := by linarith only [(hD τ hτ).2]
    apply hR
    simp [Rp, scaledRay, movingRay, hO, inner_zero_right, zero_div]
  have hL := rescaled_tangentPairing_zero M hA hrd hwd hC hrw0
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
      (hC τ hτ) (hL τ hτ) (show Rp τ 2 ≠ 0 by linarith only [(hD τ hτ).2])
  refine ⟨?_, ?_⟩
  · intro τ hτ
    refine ⟨?_, (hD τ hτ).2, hL τ hτ⟩
    linarith only [(hD τ hτ).1]
  · exact controlled_neighbor_stage_references_within hσ hσsmall hΘ hT0 hT he hε.le hI.1 hlam hsmall
      hM (scaledVelocityEntry_continuousOn a ε hMf : ∀ i j, ContinuousOn (Amat · i j) (Icc 0 T)) (scaledVelocityEntry_continuousOn a ε (fun i j => (hMf i j).add (hSf i j)) : ∀ i j, ContinuousOn (Cmat · i j) (Icc 0 T)) hP hQ hN (fun τ hτ => (hUV τ hτ).1) (fun τ hτ => (hUV τ hτ).2)
      hF (fun τ hτ => (hI.2 τ (hJ hτ)).2.1) (fun τ hτ => (hI.2 τ (hJ hτ)).2.2)
      hrInitial hvelocityInitial

end EulerPacketMovingFrame
