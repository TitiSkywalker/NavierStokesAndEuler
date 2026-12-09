module

public import Euler.PacketActivationLipschitz
public import Euler.PacketActivationInitial
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The actual source normal and the same selected terminal coordinate
give the scaled neighboring-label initial errors.  Their constants only
involve coefficient norms, the terminal size, and the stated scaling. -/

noncomputable section

namespace EulerPacketActivationHistory

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerTransversePacketProvider EulerTransverseActivationSelection
  EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketCrossProduct
  EulerPacketPrimaryFactorization EulerPacketRay

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))

theorem uncutVelocity_activation_difference ξ x y :
    ‖uncutVelocity τ hτ hτT B ξ τ x-uncutVelocity τ hτ hτT B ξ τ y‖ ≤
      historyLabelDifferenceCost B*‖x-y‖*‖ξ‖ := by
  have hx := uncutVelocity_history τ hτ hτT B ξ ⟨τ,hτ.le,le_rfl⟩ x
  have hy := uncutVelocity_history τ hτ hτT B ξ ⟨τ,hτ.le,le_rfl⟩ y
  change uncutVelocity τ hτ hτT B ξ τ x = _ at hx
  change uncutVelocity τ hτ hτT B ξ τ y = _ at hy
  rw [hx,hy]
  apply labelVelocity_point_difference B x y ξ ⟨τ,hτ.le,le_rfl⟩

theorem actual_scaled_velocity_initial_error
    m v (hm : m τ ≠ 0) (hv : v τ ≠ 0)
    ξ a ε lam (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : scaledVelocity m v (uncutVelocity τ hτ hτT B ξ · 0) τ a ε 0 0 = -lam)
    (hw : scaledVelocity m v (uncutVelocity τ hτ hτT B ξ · 0) τ a ε 0 1 = 1)
    x :
    |scaledVelocity m v (uncutVelocity τ hτ hτT B ξ · x) τ a ε 0 1-1|+
      |scaledVelocity m v (uncutVelocity τ hτ hτT B ξ · x) τ a ε 0 0+lam| ≤
      2*historyLabelDifferenceCost B*‖x‖*‖ξ‖/ε := by
  have hd := uncutVelocity_activation_difference τ hτ hτT B ξ x 0
  rw [sub_zero] at hd
  have he := scaledVelocity_initial_difference_le (m := m) (v := v)
    (x := fun s => uncutVelocity τ hτ hτT B ξ s x)
    (y := fun s => uncutVelocity τ hτ hτT B ξ s 0) (t₀ := τ) (a := a) (ε := ε)
    hm hv hε hε1 hd
  rw [hu,hw,sub_neg_eq_add] at he
  convert! he using 1 <;> ring

omit [CompleteSpace U] in
theorem actual_scaled_ray_initial_error
    m v (hm : m τ ≠ 0) (hv : v τ ≠ 0) (hmv : ⟪m τ,v τ⟫_ℝ=0)
    (hchoice : D.m₀=activationDirection (D.deformationEquiv ⟨τ,hτ.le,hτT.le⟩ 0)
      (cross (unit (m τ)) (unit (v τ))))
    a ε (hε : 0 < ε) (hε1 : ε ≤ 1) x :
    let s₀ := activationRayScale (D.deformationEquiv ⟨τ,hτ.le,hτT.le⟩ 0)
      (cross (unit (m τ)) (unit (v τ)))
    norm3 (scaledRay m v (fun s => D.normal.field (D.clamp s) x) s₀ τ a ε 0 0)
      (scaledRay m v (fun s => D.normal.field (D.clamp s) x) s₀ τ a ε 0 1)
      (scaledRay m v (fun s => D.normal.field (D.clamp s) x) s₀ τ a ε 0 2-1) ≤
      3*‖D.normal.derivative.field‖*‖x‖/(s₀*ε) := by
  dsimp
  have hd := coefficient_difference D.normal ⟨τ,hτ.le,hτT.le⟩ x 0
  rw [sub_zero,(actual_normal_of_activation_choice D ⟨τ,hτ.le,hτT.le⟩ 0 _ hchoice)] at hd
  convert! scaledRay_initial_error (m := m) (v := v)
    (r := fun s => D.normal.field (D.clamp s) x) (t₀ := τ) (a := a) (ε := ε)
    (actual_activation_scaled_ray D m v ⟨τ,hτ.le,hτT.le⟩ a ε hm hv hmv hchoice).1 hm hv hmv hε hε1 (show ‖D.normal.field (D.clamp τ) x-
      activationRayScale (D.deformationEquiv ⟨τ,hτ.le,hτT.le⟩ 0)
        (cross (unit (m τ)) (unit (v τ))) • cross (unit (m τ)) (unit (v τ))‖ ≤
      ‖D.normal.derivative.field‖*‖x‖ by rw [(Data.clamp_coe D ⟨τ,hτ.le,hτT.le⟩ : D.clamp τ = ⟨τ,hτ.le,hτT.le⟩)]; exact hd) using 1
  ring

end EulerPacketActivationHistory
