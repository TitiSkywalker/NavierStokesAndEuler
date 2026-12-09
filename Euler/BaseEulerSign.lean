module

public import Euler.ParentPacketStrainEvolution
public import Euler.BaseEulerGuards
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The first pressure numerator stays positive for the actual evolving
normal and the actual homogeneous transverse velocity. Initial plateau
data are the only geometric inputs; all time equations are constructed. -/

noncomputable section

namespace EulerBaseEulerGuards

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerParentPacketFrames EulerTransverseFrameCoordinates
  EulerPacketFirstPressureSign EulerTimeIntervalRestriction

variable {G : Parent} (L : LabelData G)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set Space) (hS : IsCompact S)

omit [CompleteSpace U] in
theorem source_normal_initial x :
    (G.transverseData m hm R S hS).normal.field G.zeroTime x=m := by
  change (G.inverse.field G.zeroTime x).adjoint m=m
  rw [(show G.inverse.field G.zeroTime x=ContinuousLinearMap.id ℝ Space by
      apply ContinuousLinearMap.ext
      exact G.inverse_initial x),adjoint_id,id_apply]

omit [CompleteSpace U] in
theorem source_frame_initial ξ x :
    (G.transverseData m hm R S hS).frame.field G.zeroTime x ξ=(R ξ : Space) := by
  change G.frame.field G.zeroTime x (R ξ : Space)=_
  rw [G.frame_initial,id_apply]

theorem source_numerator_pos ξ (hξ : ‖ξ‖=1) x
    (h0 : ⟪m,G.initialStrain.field x (R ξ : Space)⟫_ℝ=1)
    (hshort : coefficientCost L.K*G.T ≤ 1/2)
    (hsmall : firstSignRate (coefficientCost L.K) (coefficientCost L.K)*G.T ≤ 1/2)
    (t : Icc (0 : ℝ) G.T) :
    1/2 ≤ ⟪(G.transverseData m hm R S hS).normal.field t x,
      G.strain.field t x (EulerPacketForwardFactorization.uncutVelocity
        (G.transverseData m hm R S hS) ξ t x)⟫_ℝ := by
  apply uncut_numerator_pos (G.transverseData m hm R S hS) ξ x
    (G.curvature.field · x) (coefficientCost L.K) (coefficientCost L.K)
    (coefficientCost_nonneg L.K) (coefficientCost_nonneg L.K)
    (strain_norm L · x) (curvature_norm L · x)
    (G.strain_within · x) _ _ _ hshort hsmall t
  · change ‖(G.transverseData m hm R S hS).normal.field G.zeroTime x‖=1
    rw [source_normal_initial m hm R S hS]
    exact hm
  · change ‖(G.transverseData m hm R S hS).frame.field G.zeroTime x ξ‖=1
    rw [source_frame_initial m hm R S hS]
    exact (R.norm_map ξ).trans hξ
  · change ⟪(G.transverseData m hm R S hS).normal.field G.zeroTime x,
            G.strain.field G.zeroTime x ((G.transverseData m hm R S hS).frame.field G.zeroTime x ξ)⟫_ℝ=1
    simp only [source_normal_initial m hm R S hS, source_frame_initial m hm R S hS, G.strain_apply, comp_apply, G.inverse_initial]
    exact h0

end EulerBaseEulerGuards
