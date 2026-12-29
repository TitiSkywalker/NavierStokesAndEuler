module
public import NavierStokes.HolomorphicFamily
public import Mathlib.Topology.ContinuousMap.Units
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Joint analyticity from analytic disk-valued families

The fixed Cauchy contour is a bounded bilinear operation. Its kernel is
analytic in the supremum norm because inversion is analytic at units of the
Banach algebra of continuous contour functions.
-/

noncomputable section

open Set Filter Metric Complex
open scoped Topology

namespace NavierStokes.HolomorphicFamily

private def constantPath : ℂ →L[ℝ] C(Angles, ℂ) :=
  LinearMap.mkContinuous {
    toFun := ContinuousMap.const Angles
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  } 1 (by
    intro z
    simpa only [one_mul] using (ContinuousMap.norm_le _ (norm_nonneg z)).mpr (fun _ => le_rfl))

private def circlePath (c : ℂ) (σ : ℝ) : C(Angles, ℂ) :=
  ⟨fun θ => circleMap c σ θ, (continuous_circleMap c σ).comp continuous_subtype_val⟩

private def tangentPath (σ : ℝ) : C(Angles, ℂ) :=
  ⟨fun θ => circleMap 0 σ θ * I,
    ((continuous_circleMap 0 σ).comp continuous_subtype_val).mul continuous_const⟩

private theorem inversePath_apply {f : C(Angles, ℂ)} (hf : IsUnit f) (θ : Angles) :
    Ring.inverse f θ = (f θ)⁻¹ := by
  have h := congrArg (fun g : C(Angles, ℂ) => g θ) (Ring.mul_inverse_cancel f hf)
  change f θ * Ring.inverse f θ = 1 at h
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [CompleteSpace E]

end NavierStokes.HolomorphicFamily
