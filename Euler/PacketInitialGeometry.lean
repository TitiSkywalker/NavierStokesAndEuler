module

public import Euler.PacketScaledVelocity
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The physical activation data give the scaled initial conditions. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketCrossProduct
  EulerPacketRay InnerProductSpace

theorem scaledRay_initial {m v r} {s₀ t₀ a ε}
    (hs₀ : s₀ ≠ 0) (hm0 : m t₀ ≠ 0) (hv0 : v t₀ ≠ 0) (hmv : ⟪m t₀,v t₀⟫_ℝ = 0)
    (hr : r t₀ = s₀ • cross (unit (m t₀)) (unit (v t₀))) :
    scaledRay m v r s₀ t₀ a ε 0 = ![0,0,1] := by
  funext i
  fin_cases i <;> norm_num [scaledRay, physicalTime, (fun i ↦ show movingRay m v r t₀ i = s₀*(if i = 2 then 1 else 0) by
      change ⟪frame (unit (m t₀)) (unit (v t₀)) i,r t₀⟫_ℝ = _
      rw [hr]
      change ⟪frame (unit (m t₀)) (unit (v t₀)) i,
        s₀ • frame (unit (m t₀)) (unit (v t₀)) 2⟫_ℝ = _
      rw [real_inner_smul_right, (orthonormal_iff_ite.1 (frame_orthonormal (unit (m t₀)) (unit (v t₀))
          (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv)))]), rayScale, Fin.ext_iff, hs₀]

/-- The signed physical `p` component in (26) becomes a nonnegative
scalar initial slope, with the expected factor `ε⁻¹`. -/
theorem activation_scaled_velocity {m v w} {t₀ a ε C γ}
    (hε : 0 < ε) (hγlo : -C ≤ γ) (hγhi : γ ≤ 0)
    (hp : ⟪unit (m t₀),w t₀⟫_ℝ = γ) (hq : ⟪unit (v t₀),w t₀⟫_ℝ = 1) :
    0 ≤ -γ/ε ∧ -γ/ε ≤ C/ε ∧
      scaledVelocity m v w t₀ a ε 0 0 = -(-γ/ε) ∧
      scaledVelocity m v w t₀ a ε 0 1 = 1 := by
  refine ⟨div_nonneg (neg_nonneg.2 hγhi) hε.le,
    div_le_div_of_nonneg_right (by linarith only [hγlo]) hε.le, ?_, (show scaledVelocity m v w t₀ a ε 0 1 = 1 by
        norm_num [scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame,
          velocityScale, Fin.ext_iff, hq])⟩
  rw [(show scaledVelocity m v w t₀ a ε 0 0 = γ/ε by
      norm_num [scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame,
        velocityScale, Fin.ext_iff, hp])]
  ring

end EulerPacketMovingFrame
