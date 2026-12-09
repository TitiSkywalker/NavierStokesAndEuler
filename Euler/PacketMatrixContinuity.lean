module

public import Euler.PacketPhysicalCoefficients
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Continuity of the actual rescaled moving-frame matrices. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace

theorem rescaledFrame_continuousOn (B D : ℝ → Space →L[ℝ] Space)
    {m v} {S U} {t₀ a ε}
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hDc : ContinuousOn D S)
    (hm : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hv : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t)+
      (2*⟪m t,(B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t,v t⟫_ℝ = 0) :
    ∀ i j, ContinuousOn (rescaledFrame D m v t₀ a ε · i j) U := by
  have ht : ContinuousOn (physicalTime t₀ a ε) U := by unfold physicalTime; fun_prop
  have hf : ∀ i, ContinuousOn (normalizedFrame m v · i) S := by
    intro i t hts
    exact (normalizedFrame_hasDerivWithinAt (B t) (hm t hts) (hv t hts)
      (hm0 t hts) (hv0 t hts) (hmv t hts) i).continuousWithinAt
  intro i j
  exact ((hf i).comp ht hmap).inner ((hDc.comp ht hmap).clm_apply ((hf j).comp ht hmap))

theorem frameSkew_continuousOn {B : ℝ → Fin 3 → Fin 3 → ℝ} {U}
    (hB : ∀ i j, ContinuousOn (B · i j) U) :
    ∀ i j, ContinuousOn (fun τ => frameSkew (B τ) i j) U := by
  intro i j
  unfold frameSkew
  split_ifs <;> fun_prop

theorem scaledRayEntry_continuousOn {M S : ℝ → Fin 3 → Fin 3 → ℝ} {U}
    a ε (hM : ∀ i j, ContinuousOn (M · i j) U)
    (hS : ∀ i j, ContinuousOn (S · i j) U) :
    ∀ i j, ContinuousOn (fun τ => scaledRayEntry a ε (M τ) (S τ) i j) U := by
  intro i j
  unfold scaledRayEntry
  fun_prop

theorem scaledVelocityEntry_continuousOn {M : ℝ → Fin 3 → Fin 3 → ℝ} {U}
    a ε (hM : ∀ i j, ContinuousOn (M · i j) U) :
    ∀ i j, ContinuousOn (fun τ => scaledVelocityEntry a ε (M τ) i j) U := by
  intro i j
  unfold scaledVelocityEntry
  fun_prop

end EulerPacketMovingFrame
