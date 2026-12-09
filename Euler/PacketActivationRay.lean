module

public import Euler.PacketInitialGeometry
public import Euler.PacketPrimaryDynamics
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The literal normalized covector choice for the next source normal.
It has unit length and its inverse-transpose transport is exactly the
prescribed old-frame cross direction, with a positive scale. -/

noncomputable section

namespace EulerPacketMovingFrame

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerPacketNormalizedPrimary
  EulerPacketCrossProduct EulerTransversePacketProvider

def activationDirection (F : Space ≃L[ℝ] Space) (n : Space) : Space :=
  unit (F.toContinuousLinearMap.adjoint n)

def activationRayScale (F : Space ≃L[ℝ] Space) (n : Space) : ℝ :=
  ‖F.toContinuousLinearMap.adjoint n‖⁻¹

theorem inverse_adjoint_forward_adjoint (F : Space ≃L[ℝ] Space) n :
    F.symm.toContinuousLinearMap.adjoint (F.toContinuousLinearMap.adjoint n)=n := by
  change (F.symm.toContinuousLinearMap.adjoint.comp F.toContinuousLinearMap.adjoint) n=n
  rw [← adjoint_comp,(show F.toContinuousLinearMap.comp F.symm.toContinuousLinearMap=ContinuousLinearMap.id ℝ Space by
      apply ContinuousLinearMap.ext
      intro v
      exact F.apply_symm_apply v),adjoint_id]
  rfl

theorem forward_adjoint_ne_zero (F : Space ≃L[ℝ] Space) {n} (hn : n ≠ 0) :
    F.toContinuousLinearMap.adjoint n ≠ 0 := by
  intro hz
  have h := inverse_adjoint_forward_adjoint F n
  rw [hz,map_zero] at h
  exact hn h.symm

theorem activationDirection_unit F {n} (hn : n ≠ 0) :
    ‖activationDirection F n‖=1 := unit_norm (forward_adjoint_ne_zero F hn)

theorem activationRayScale_pos F {n} (hn : n ≠ 0) :
    0 < activationRayScale F n := inv_pos.2 (norm_pos_iff.2 (forward_adjoint_ne_zero F hn))

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

theorem actual_normal_of_activation_choice t x n
    (hchoice : D.m₀=activationDirection (D.deformationEquiv t x) n) :
    D.normal.field t x=activationRayScale (D.deformationEquiv t x) n • n := by
  change (D.FInv.field t x).adjoint D.m₀=_
  rw [hchoice]
  exact (fun F ↦ show F.symm.toContinuousLinearMap.adjoint (activationDirection F n)=activationRayScale F n • n by simp [activationDirection,activationRayScale,unit,map_smul,inverse_adjoint_forward_adjoint]) (D.deformationEquiv t x)

theorem actual_activation_scaled_ray m v t₀ a ε
    (hm : m t₀ ≠ 0) (hv : v t₀ ≠ 0) (hmv : ⟪m t₀,v t₀⟫_ℝ=0)
    (hchoice : D.m₀=activationDirection (D.deformationEquiv t₀ 0)
      (cross (unit (m t₀)) (unit (v t₀)))) :
    let s₀ := activationRayScale (D.deformationEquiv t₀ 0) (cross (unit (m t₀)) (unit (v t₀)))
    0 < s₀ ∧ scaledRay m v (fun s => D.normal.field (D.clamp s) 0) s₀ t₀ a ε 0 = ![0,0,1] := by
  dsimp
  have hA := activationRayScale_pos (D.deformationEquiv t₀ 0) (show cross (unit (m t₀)) (unit (v t₀)) ≠ 0 by
      have hn' : ‖cross (unit (m t₀)) (unit (v t₀))‖=1 := ((frame_orthonormal (unit (m t₀)) (unit (v t₀))
          (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)).norm_eq_one 2)
      intro hz
      rw [hz,norm_zero] at hn'
      norm_num at hn')
  refine ⟨hA,scaledRay_initial hA.ne' hm hv hmv ?_⟩
  rw [Data.clamp_coe]
  exact actual_normal_of_activation_choice D t₀ 0 _ hchoice

end EulerPacketMovingFrame
