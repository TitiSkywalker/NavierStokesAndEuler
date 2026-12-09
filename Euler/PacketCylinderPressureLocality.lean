module

public import Euler.PacketCylinderScalarGradient
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Spatial support and joint parity of the literal pressure-gradient term. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketPointJets EulerPacketProfileRecursion
open scoped Topology ContDiff

theorem pressureGradient_eq_spatialDual p z :
    pressureGradient p z = (toDual ℝ Space).symm
      ((fderiv ℝ (fun y => p (z.1,y)) z.2).comp (inl ℝ Space ℝ)) := by
  exact congrArg (toDual ℝ Space).symm (show (pressureJet p z).2.comp spatialInjection =
      (fderiv ℝ (fun y => p (z.1,y)) z.2).comp (inl ℝ Space ℝ) by
      apply ContinuousLinearMap.ext
      intro v
      simp [comp_apply,pressureJet_space,inl_apply])

theorem pressureGradient_zero_outside p t
    S (hS : IsClosed S)
    (hp : ∀ x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0) x (hx : x ∉ S) θ :
    pressureGradient p (t,(x,θ)) = 0 := by
  rw [pressureGradient_eq_spatialDual,(show fderiv ℝ (fun y => p (t,y)) (x,θ) = 0 by
      simpa [fderiv_const_apply] using (show (fun y => p (t,y)) =ᶠ[𝓝 (x,θ)] (fun _ => (0 : ℝ)) by
          filter_upwards [((hS.isOpen_compl.preimage continuous_fst).mem_nhds hx : {y | y.1 ∈ Sᶜ} ∈ 𝓝 (x,θ))] with y hy
          exact hp y.1 hy y.2).fderiv_eq (𝕜 := ℝ)),zero_comp,map_zero]

theorem pressureGradient_odd p t
    (hp : ContDiff ℝ ∞ (fun y : LiftTangent => p (t,y)))
    (heven : ∀ x θ, p (t,(-x,-θ)) = p (t,(x,θ))) x θ :
    pressureGradient p (t,(-x,-θ)) = -pressureGradient p (t,(x,θ)) := by
  have heq : (fun y => p (t,-y)) = (fun y => p (t,y)) :=
    funext (fun y => heven y.1 y.2)
  rw [pressureGradient_eq_spatialDual,pressureGradient_eq_spatialDual]
  change (toDual ℝ Space).symm
    ((fderiv ℝ (fun y => p (t,y)) (-(x,θ))).comp (inl ℝ Space ℝ)) = _
  rw [(show fderiv ℝ (fun y => p (t,y)) (-(x,θ)) =
      -fderiv ℝ (fun y => p (t,y)) (x,θ) by
      simpa [neg_neg] using congrArg Neg.neg (show fderiv ℝ (fun y => p (t,y)) (x,θ) =
        -fderiv ℝ (fun y => p (t,y)) (-(x,θ)) by simpa [Function.comp_def,heq,comp_neg,comp_id] using (((hp.differentiable (by simp) (-(x,θ))).hasFDerivAt).comp (x,θ)
            ((hasFDerivAt_id (𝕜 := ℝ) (x,θ)).neg)).fderiv).symm),neg_comp,map_neg]

end EulerPacketCylinderField
