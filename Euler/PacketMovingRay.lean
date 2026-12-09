module

public import Euler.PacketMovingFrame
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The physical ray ODE in the actual normalized moving frame. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary InnerProductSpace ContinuousLinearMap

theorem frame_inner_expand p q
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) x y :
    (∑ j, ⟪frame p q j,x⟫_ℝ * ⟪frame p q j,y⟫_ℝ) = ⟪x,y⟫_ℝ := by
  have hb := (frameBasis p q hp hq hpq).sum_inner_mul_inner x y
  simp [frameBasis_apply] at hb
  calc
    (∑ j, ⟪frame p q j,x⟫_ℝ * ⟪frame p q j,y⟫_ℝ) =
        ∑ j, ⟪x,frame p q j⟫_ℝ * ⟪frame p q j,y⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm x (frame p q j)]
    _ = _ := hb

theorem movingRayRate_identity B M p q x
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) i :
    -⟪M (frame p q i),x⟫_ℝ + ⟪frameRate B p q i,x⟫_ℝ =
      -(∑ j, (frameMatrix M p q j i -
        EulerPacketRay.frameSkew (frameMatrix B p q) j i) * ⟪frame p q j,x⟫_ℝ) := by
  simp_rw [(fun j ↦ ((frameRate_skew B p q hp hq hpq j i).symm : EulerPacketRay.frameSkew (frameMatrix B p q) j i =
      ⟪frame p q j,frameRate B p q i⟫_ℝ)), frameMatrix, sub_mul, Finset.sum_sub_distrib]
  rw [frame_inner_expand p q hp hq hpq, frame_inner_expand p q hp hq hpq]
  ring

def movingRay (m v r : ℝ → Space) (t : ℝ) (i : Fin 3) : ℝ :=
  ⟪normalizedFrame m v t i,r t⟫_ℝ

/-- The same physical coordinate equation holds with one-sided endpoint derivatives. -/
theorem movingRay_hasDerivWithinAt B M
    {m v r} {t} {S}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hr : HasDerivWithinAt r (-M.adjoint (r t)) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) i :
    HasDerivWithinAt (movingRay m v r · i)
      (-(∑ j, (frameMatrix M (unit (m t)) (unit (v t)) j i -
        EulerPacketRay.frameSkew (frameMatrix B (unit (m t)) (unit (v t))) j i) *
          movingRay m v r t j)) S t := by
  simpa [movingRay, normalizedFrame, inner_neg_right, adjoint_inner_right, (movingRayRate_identity B M (unit (m t)) (unit (v t)) (r t)
      (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv) i)] using ((normalizedFrame_hasDerivWithinAt B hm hv hm0 hv0 hmv i).inner ℝ hr)

end EulerPacketMovingFrame
