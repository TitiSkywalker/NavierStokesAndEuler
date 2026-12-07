module

public import Euler.PacketProfileEnvelope
public import Euler.PacketGeometryJoinedBudget
public import Euler.ParentForwardGeometryInput
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics
public import Euler.PacketParentCoefficientBounds

@[expose] public section

/-! The chosen geometric growth profile carries a polynomial amplitude
bound. This controls the actual grade scale, including its history part. -/

noncomputable section

namespace EulerPacketSourceGeometry.ParentFrame

open Set InnerProductSpace EulerSmoothLimit EulerPacketMovingFrame
  EulerPacketNormalizedPrimary EulerPacketCrossProduct EulerTransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {τ : ℝ} (P : ParentFrame D τ) (hτ : 0 < τ) (hτT : τ < D.T)

theorem rayScale_inv_le_frameBound : (P.rayScale hτ hτT)⁻¹ ≤ D.frameBound := by
  have hn := (frame_orthonormal (unit (P.m τ)) (unit (P.v τ))
    (unit_inner_self (P.ray_nonzero τ ⟨le_rfl,hτT.le⟩))
    (unit_inner_self (P.velocity_nonzero τ ⟨le_rfl,hτT.le⟩))
    (unit_inner_zero (P.tangent τ ⟨le_rfl,hτT.le⟩))).norm_eq_one 2
  change ‖cross (unit (P.m τ)) (unit (P.v τ))‖=1 at hn
  exact (D.activationRayScale_bounds ⟨τ,hτ.le,hτT.le⟩
    (cross (unit (P.m τ)) (unit (P.v τ))) hn).2.2

end EulerPacketSourceGeometry.ParentFrame

namespace EulerPacketSourceGeometry.Guards

open Set EulerSmoothLimit EulerTransversePacketProvider EulerGevrey
  EulerPacketTimeProfile EulerPacketCylinderField

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (J : Guards hτ hτT P H)
  (hball : (1/2 : ℝ) ≤ J.radius)

theorem sourceGrowthProfile_amplitude_frame (t : Icc (0 : ℝ) (D.T-τ)) :
    J.primaryAmplitude hball*J.sourceGrowthProfile hball t ≤
      8*Real.exp 6*J.δ*J.hchild*D.frameBound := by
  apply (J.sourceGrowthProfile_amplitude hball t).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (P.rayScale_inv_le_frameBound hτ hτT)
    (by positivity [J.delta_nonneg,J.child_nonneg])

variable (L : EulerTransversePacketJoin.Budget D τ hτ hτT H (Fin 4) 6)
  (hg : L.g=J.sourceGrowthProfile hball)

include hg in
theorem budget_fullProfile_amplitude (t : Icc (0 : ℝ) D.T) :
    J.primaryAmplitude hball*L.fullProfile t ≤
      8*Real.exp 6*J.δ*J.hchild*(1+L.C₀) := by
  have hF : ∀ t x, ‖D.F.field t x‖ ≤ L.C₀ := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
      Nat.cast_one,pow_zero,mul_one,one_pow] using L.frame_bound 0 t x
  have hframe := D.frameBound_le_of_frame L.C₀ L.C₀_nonneg hF
  have hf (s : Icc (0 : ℝ) (D.T-τ)) :
      J.primaryAmplitude hball*L.g s ≤ 8*Real.exp 6*J.δ*J.hchild*(1+L.C₀) := by
    rw [hg]
    exact (J.sourceGrowthProfile_amplitude_frame hball s).trans
      (mul_le_mul_of_nonneg_left hframe (by positivity [J.delta_nonneg,J.child_nonneg]))
  have ha := hf ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  rw [L.initial_one,mul_one] at ha
  exact EulerElapsedTimePathGluing.smul_profile_le D.T τ hτ.le hτT.le L.g L.initial_one
    (J.primaryAmplitude hball) _ ha hf t

end EulerPacketSourceGeometry.Guards

namespace EulerPacketSourceGeometry.ForwardGuards

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketTimeProfile

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (J : ForwardGuards P)
  (hball : (1/2 : ℝ) ≤ J.radius)
  (L : EulerTransversePacketForward.Budget D (Fin 4) 6)
  (hg : L.g=J.sourceGrowthProfile hball)

include hg in
theorem budget_profile_amplitude (t : Icc (0 : ℝ) D.T) :
    J.primaryAmplitude hball*L.g t ≤ 8*Real.exp 6*J.δ*J.hchild := by
  rw [hg]
  exact J.sourceGrowthProfile_amplitude hball t

end EulerPacketSourceGeometry.ForwardGuards
