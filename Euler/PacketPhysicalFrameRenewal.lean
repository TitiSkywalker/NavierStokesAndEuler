module

public import Euler.PacketFrameRenewalAlgebra
public import Euler.PacketOrientedCoordinates
public import Euler.PacketPhysicalSize
public import Aesop.BuiltinRules
public import Batteries.Logic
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
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Real

@[expose] public section

/-!
The source's next-frame scalar formulas represent the actual normalized
physical ray and velocity.  Orientation, physical norms, and pressure
numerators are identified exactly before any quantitative estimate is used.
-/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketCrossProduct
  EulerPacketRay EulerPacketFrameStability InnerProductSpace ContinuousLinearMap

theorem physical_pressure_ratio M m v r w
    {s₀ t₀ a ε τ} (ha : a ≠ 0) (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    ⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      s₀*a*V 1*velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1) := by
  rw [← movingFlux_eq M m v r w _ hm hv hmv, movingFlux_scaling M m v r w ha hs₀ hε,
    velocityNumerator_homogeneous _ _ _ _ _ _ _ hV]
  dsimp
  ring

theorem physical_cross_ratio M m v r w
    {s₀ t₀ a ε τ} (ha : a ≠ 0) (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
        M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      s₀*a*(V 1)^2*frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
        (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
        (rowAction A 2 (V 0/V 1) (V 2/V 1)) := by
  let p := unit (m (physicalTime t₀ a ε τ))
  let q := unit (v (physicalTime t₀ a ε τ))
  have hp : ⟪p,p⟫_ℝ = 1 := unit_inner_self hm
  have hq : ⟪q,q⟫_ℝ = 1 := unit_inner_self hv
  have hpq : ⟪p,q⟫_ℝ = 0 := unit_inner_zero hmv
  have hA (i : Fin 3) : frameCoordinates p q (M (w (physicalTime t₀ a ε τ))) i =
      ∑ j, frameMatrix M p q i j*movingVelocity m v w (physicalTime t₀ a ε τ) j :=
    (frame_action M p q (w (physicalTime t₀ a ε τ)) hp hq hpq i).symm
  rw [(show ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
      M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      ∑ i, (_root_.crossProduct (movingRay m v r (physicalTime t₀ a ε τ))
        (movingVelocity m v w (physicalTime t₀ a ε τ))) i *
          (∑ j, frameMatrix M p q i j*movingVelocity m v w (physicalTime t₀ a ε τ) j) by
      have h := cross_inner_coordinates p q (r (physicalTime t₀ a ε τ))
        (w (physicalTime t₀ a ε τ)) (M (w (physicalTime t₀ a ε τ))) hp hq hpq
      simp [hA] at h
      have hR : frameCoordinates p q (r (physicalTime t₀ a ε τ)) =
          movingRay m v r (physicalTime t₀ a ε τ) := rfl
      have hW : frameCoordinates p q (w (physicalTime t₀ a ε τ)) =
          movingVelocity m v w (physicalTime t₀ a ε τ) := rfl
      rw [hR, hW] at h
      simpa [Fin.sum_univ_three] using h)]
  rw [(funext fun j => (scaledRay_restore m v r hs₀ hε j).symm : movingRay m v r (physicalTime t₀ a ε τ) =
      fun j => s₀*rayScale ε j*scaledRay m v r s₀ t₀ a ε τ j), (funext fun j => (scaledVelocity_restore m v w hε j).symm : movingVelocity m v w (physicalTime t₀ a ε τ) =
      fun j => velocityScale ε j*scaledVelocity m v w t₀ a ε τ j)]
  exact scaling_cross_flux ha s₀ ε (frameMatrix M p q)
    (scaledRay m v r s₀ t₀ a ε τ) (scaledVelocity m v w t₀ a ε τ) hV

/-- Exact source (34) quantities for the actual next normalized frame. -/
theorem physical_frame_formulas M m v r w
    {s₀ t₀ a ε τ} (ha : a ≠ 0) (hs₀ : 0 < s₀) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hr : r (physicalTime t₀ a ε τ) ≠ 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε τ 1) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    let D := rayDenominator ε (R 0) (R 1) (R 2)
    let E := velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1)
    let J := velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1)
    let C := frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
      (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
      (rowAction A 2 (V 0/V 1) (V 2/V 1))
    normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ))/a =
        J/(sqrt D*sqrt E) ∧
      normalizedTilt M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) =
        C/(J*sqrt E) := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
  let D := rayDenominator ε (R 0) (R 1) (R 2)
  let E := velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1)
  let J := velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1)
  let C := frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
    (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
    (rowAction A 2 (V 0/V 1) (V 2/V 1))
  change normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ))/a =
      J/(sqrt D*sqrt E) ∧
    normalizedTilt M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) = C/(J*sqrt E)
  have hA := ne_of_gt hs₀
  have hB : V 1 ≠ 0 := ne_of_gt hV
  have hF : sqrt D ≠ 0 := ne_of_gt (sqrt_pos.2 (show 0 < D by
      exact lt_of_le_of_ne (show 0 ≤ D by dsimp [D, rayDenominator]; positivity) (Ne.symm (scaled_denominator_ne_zero m v r hA hε hm hv hmv hr : D ≠ 0))))
  have hwn : ‖w (physicalTime t₀ a ε τ)‖ = V 1*sqrt E := by grind [abs_of_pos hV, velocityDirectionNormSq, velocityDenominator, abs_of_pos, scaledVelocity_norm_ratio]
  have hC : ⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ = s₀*a*V 1*J :=
    physical_pressure_ratio M m v r w ha hA hε hm hv hmv hB
  have hE : ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
      M (w (physicalTime t₀ a ε τ))⟫_ℝ = s₀*a*(V 1)^2*C :=
    physical_cross_ratio M m v r w ha hA hε hm hv hmv hB
  constructor
  · grind [normalizedCoupling_eq, abs_of_pos hs₀, abs_of_pos, scaledRay_norm]
  · by_cases hJ : J = 0
    · grind [normalizedCoupling_eq, mul_zero, zero_div, normalizedTilt, zero_mul, div_zero]
    · have hD : ⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ ≠ 0 := by
        rw [hC]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA ha) hB) hJ
      rw [normalizedTilt_eq M _ _ hr (show w (physicalTime t₀ a ε τ) ≠ 0 by
          intro hz
          rw [hz, norm_zero] at hwn
          exact (mul_ne_zero hB (ne_of_gt (sqrt_pos.2 (velocityDenominator_pos ε (V 0/V 1) (V 2/V 1) : 0 < E)) : sqrt E ≠ 0)) hwn.symm) hD, hC, hE, hwn]
      field_simp

end EulerPacketMovingFrame
