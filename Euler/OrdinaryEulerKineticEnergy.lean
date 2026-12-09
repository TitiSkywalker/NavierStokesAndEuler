module

public import Euler.OrdinaryEulerGradientControl
public import Euler.OrdinaryHelmholtzField
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact conservation of kinetic energy for the ordinary smooth Euler
class, using the genuine noncompact transport and pressure cancellations. -/

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set InnerProductSpace EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  EulerContinuousTimeIntegral

variable {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)

theorem kineticEnergy_conserved t :
    ‖(U.velocity t).toLp‖^2=‖(U.velocity ⟨0,le_rfl,hT⟩).toLp‖^2 := by
  simpa [map_zero,ContinuousMap.zero_apply,add_zero,
    projIcc_of_mem hT t.property,projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)] using (eq_initial_add_integral T hT (0 : C(Icc (0 : ℝ) T,ℝ))
        (fun r => ‖(U.velocity (projIcc 0 T hT r)).toLp‖^2)
        (fun s => (fun (t : Icc (0 : ℝ) T) ↦ show HasDerivWithinAt (fun r => ‖(U.velocity (projIcc 0 T hT r)).toLp‖^2)
            0 (Icc (0 : ℝ) T) t by
            have h := (U.velocityPath_hasDerivWithinAt t).norm_sq
            rw [U.velocityPath_extend] at h
            simpa [projIcc_of_mem hT t.property,(fun t ↦ show ⟪(U.velocity t).toLp,(U.derivative t).toLp⟫_ℝ=0 by
                rw [real_inner_comm,U.derivative_eq_eulerRhs,eulerRhs,toLp_fieldNeg,toLp_addField,
                  inner_neg_left,inner_add_left,(advection_inner_zero (U.velocity t) (U.velocity t) (solenoidal_representative_divergence _ (U.solenoidal t)
                      (U.velocity t).field (U.velocity t).smooth (U.velocity t).toLp_ae)),(pressure_pairing_zero (U.gradient t) (U.solenoidal t)),add_zero,neg_zero]),mul_zero] using h) s) t)

theorem velocity_norm_conserved t :
    ‖(U.velocity t).toLp‖=‖(U.velocity ⟨0,le_rfl,hT⟩).toLp‖ := by
  nlinarith only [(U.kineticEnergy_conserved t),norm_nonneg (U.velocity t).toLp,norm_nonneg (U.velocity ⟨0,le_rfl,hT⟩).toLp]

end EulerOrdinarySobolev.Evolution
