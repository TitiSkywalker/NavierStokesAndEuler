module

public import Euler.PacketWithinStage
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Ray control for the genuine within-interval packet equations. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketPerturbation EulerClosedIntervalDerivativeExtension

theorem ray_closeness_within
    {β Θ T e} {A : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 < T) (hT : T ≤ Θ)
    (he : 0 ≤ e) (hsmall : 400*e*Θ^5 ≤ 1)
    (hAc : ∀ i j, ContinuousOn (A · i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (A t 0 0*P t+A t 0 1*Q t+A t 0 2*N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (A t 1 0*P t+A t 1 1*Q t+A t 1 2*N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (A t 2 0*P t+A t 2 1*Q t+A t 2 2*N t) (Icc 0 T) t)
    (hclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j-idealRayEntry β i j| ≤ e)
    (hinitial : norm3 (P 0) (Q 0) (N 0-1) ≤ e) :
    ∀ t ∈ Icc 0 T,
      norm3 (P t-β*t^2) (Q t+2*β*t) (N t-1) ≤ 200*e*Θ^5 ∧ 1/2 ≤ N t := by
  obtain ⟨P', hB, hP'⟩ := exists_extension hT0 hP
  obtain ⟨Q', hC, hQ'⟩ := exists_extension hT0 hQ
  obtain ⟨N', hA, hN'⟩ := exists_extension hT0 hN
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  intro t ht
  simpa [hB ht, hC ht, hA ht] using (ray_closeness_of_coefficient_error hβ hβupper hΘ hT0.le hT he hsmall
      hAc (show ∀ t ∈ Icc 0 T, HasDerivAt P'
        (A t 0 0*P' t+A t 0 1*Q' t+A t 0 2*N' t) t by
          intro t ht
          simpa [hB ht, hC ht, hA ht] using hP' t ht) (show ∀ t ∈ Icc 0 T, HasDerivAt Q'
        (A t 1 0*P' t+A t 1 1*Q' t+A t 1 2*N' t) t by
          intro t ht
          simpa [hB ht, hC ht, hA ht] using hQ' t ht) (show ∀ t ∈ Icc 0 T, HasDerivAt N'
        (A t 2 0*P' t+A t 2 1*Q' t+A t 2 2*N' t) t by
          intro t ht
          simpa [hB ht, hC ht, hA ht] using hN' t ht) hclose (show norm3 (P' 0) (Q' 0) (N' 0-1) ≤ e by simpa [hB h0, hC h0, hA h0] using hinitial)) t ht

end EulerPacketMovingFrame
