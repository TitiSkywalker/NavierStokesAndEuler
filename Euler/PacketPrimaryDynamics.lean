module

public import Euler.PacketPrimaryScaling
public import Euler.PacketPrimaryFullShear
public import Euler.TransversePacketHomogeneity
public import Euler.TransversePacketPrimaryHomogeneity
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderNameHint
public import Init.BinderPredicates
public import Init.Classical
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Euler.FixedEndpointClassical
public import Euler.PacketPrimaryFactorization
public import Euler.TransversePacketTimeData

@[expose] public section

/-! Tangency, the physical tangent ODE, and nonvanishing of the actual
canonical primary. Nonvanishing follows from the prescribed nonzero
terminal displacement, rather than from an assumption on the solved velocity. -/

noncomputable section

namespace EulerLinearDuhamel.Evolution

open Set ContinuousLinearMap EulerVolterraConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {hT : 0 ≤ T} {G : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

/-- A zero of a genuine homogeneous solution propagates in either time direction. -/
theorem homogeneous_zero_at (U : Evolution T hT G) (f : ℝ → E)
    (hf : ∀ t,
      HasDerivWithinAt f (G t (f t)) (Icc (0 : ℝ) T) t)
    (s t : Icc (0 : ℝ) T) (hs : f s = 0) : f t = 0 := by
  let q : ℝ → E := fun r => extendPath T hT U.backward r (f r)
  have h := congrArg (U.forward t) (show U.backward t (f t) = 0 by simpa only [q,extendPath,projIcc_of_mem hT t.property] using (show q t = q s by
      simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (show ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt q 0 (Icc (0 : ℝ) T) r by
            intro r hr
            convert! ((U.backward_derivative ⟨r,hr⟩).clm_apply (hf ⟨r,hr⟩)) using 1
            · simp only [neg_apply,comp_apply,extendPath,projIcc_of_mem hT hr]
              abel)
          (fun r hr => by simp) (convex_Icc (0 : ℝ) T) s.property t.property)).trans (show q s = 0 by simp only [q,hs,map_zero]))
  change ((U.forward t).comp (U.backward t)) (f t) = U.forward t 0 at h
  simpa only [U.forward_backward,id_apply,map_zero] using h

end EulerLinearDuhamel.Evolution

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerVolterraConvolution
  EulerTransverseEndpointCoordinates EulerFixedEndpointClassical

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- A nonzero terminal coordinate forces the actual physical history
velocity to be nonzero at some time. -/
theorem labelVelocity_exists_ne_zero x ξ (hξ : ξ ≠ 0) :
    ∃ t, D.labelVelocity x ξ t ≠ 0 := by
  by_contra hn
  push Not at hn
  let z := displacement T D.time_pos.le (D.labelFrame x) (D.labelFrameDerivative x)
    (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
    D.potential D.potential_nonneg (D.labelHessian_upper x) D.small ξ
  exact hξ ((show extendPath T D.time_pos.le z T = ξ by
      rw [extendPath,projIcc_of_mem D.time_pos.le (show T ∈ Icc (0 : ℝ) T from ⟨D.time_pos.le,le_rfl⟩)]
      exact displacement_terminal T D.time_pos.le (D.labelFrame x) (D.labelFrameDerivative x)
        (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
        D.potential D.potential_nonneg (D.labelHessian_upper x) D.small D.time_pos ξ).symm.trans ((show extendPath T D.time_pos.le z T = extendPath T D.time_pos.le z 0 by
            simpa [zero_mul,norm_le_zero_iff,sub_eq_zero] using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (show ∀ t ∈ Icc (0 : ℝ) T,
                HasDerivWithinAt (extendPath T D.time_pos.le z) 0 (Icc (0 : ℝ) T) t by
                  intro t ht
                  have h := EulerFixedEndpointClassical.displacement_hasDerivWithinAt T D.time_pos.le (D.labelFrame x)
                    (D.labelFrameDerivative x) (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x)
                    (D.labelFrame_derivative x) D.potential D.potential_nonneg (D.labelHessian_upper x) D.small
                    (D.labelFrameSecond x) D.time_pos (D.labelFrame_second_derivative x) (D.labelFrame_equation x)
                    ξ ⟨t,ht⟩
                  change HasDerivWithinAt (extendPath T D.time_pos.le z) (D.labelCoordinate x ξ ⟨t,ht⟩)
                    (Icc (0 : ℝ) T) t at h
                  rwa [(show ∀ t, D.labelCoordinate x ξ t = 0 by
                      intro t
                      have h := D.labelFrame_lower x t (D.labelCoordinate x ξ t)
                      change D.lower*‖D.labelCoordinate x ξ t‖^2 ≤ ‖D.labelVelocity x ξ t‖^2 at h
                      rw [hn t,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
                      have hs : ‖D.labelCoordinate x ξ t‖^2 ≤ 0 := nonpos_of_mul_nonpos_right h D.lower_pos
                      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (D.labelCoordinate x ξ t)]))] at h)
                (fun r hr => by simp) (convex_Icc (0 : ℝ) T)
                (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,D.time_pos.le⟩)
                (show T ∈ Icc (0 : ℝ) T from ⟨D.time_pos.le,le_rfl⟩))).trans (show extendPath T D.time_pos.le z 0 = 0 by
      rw [extendPath,projIcc_of_mem D.time_pos.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,D.time_pos.le⟩)]
      exact displacement_initial T D.time_pos.le (D.labelFrame x) (D.labelFrameDerivative x)
        (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
        D.potential D.potential_nonneg (D.labelHessian_upper x) D.small ξ)))

end EulerCylinderDirichlet.Coefficients

namespace EulerPacketPrimaryFactorization

open Set InnerProductSpace EulerSmoothLimit EulerTransversePacketProvider
  EulerPacketTerminalDatum EulerTransversePacketPrimary EulerSpatialCutoffs
  EulerLinearDuhamel EulerVolterraConvolution

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)

omit [CompleteSpace U] in
theorem canonicalNormal_equation t x :
    HasDerivWithinAt (fun s => D.normal.field (D.clamp s) x)
      (-(D.M.field t x).adjoint (D.normal.field t x)) (Icc (0 : ℝ) D.T) t := by
  simpa [extendPath,Data.clamp,projIcc_of_mem D.T_pos.le t.property,
    Data.normalDerivative_apply] using D.normal_hasDerivWithinAt t t.property x

end EulerPacketPrimaryFactorization
