module

public import Euler.MeanGradientTestSpace
public import Euler.MeanSpatialEvaluation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Strong ordinary L² spatial derivatives are the classical derivatives of the reconstructed field. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerVectorCalculus
  EulerMeanGradientTest
open scoped ContDiff

/-- The classical directional derivative is exactly the reconstructed strong derivative. -/
theorem fderiv_representative_apply u hu v x :
    fderiv ℝ (representative u hu) x v =
      representative (orbitDerivative u v) (orbitDerivative_smooth u hu v) x := by
  exact (congrFun (representative_unique (orbitDerivative u v) (orbitDerivative_smooth u hu v)
       (fderiv ℝ (representative u hu) · v)
       (((representative_smooth u hu).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
       ((show (orbitDerivative u v : Space → Space) =ᵐ[volume]
      fun x => fderiv ℝ (representative u hu) x v by
           apply EulerStrongSmoothJet.lp_derivative_ae volume
             (fun t => translation (t•v) u) (orbitDerivative u v)
             (fun t x => representative u hu (x+t•v))
             (fderiv ℝ (representative u hu) · v)
             _ (orbitDerivative_hasDerivAt u hu v) ((fun u
               hu (v x : Space) ↦ show HasDerivAt (fun t : ℝ => representative u hu (x+t•v))
                 (fderiv ℝ (representative u hu) x v) 0 by
                 simpa [Function.comp_def] using (((representative_smooth u hu).differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) (show HasDerivAt (fun t => x+t•v) v 0 by
                     simpa [id_eq, one_smul] using
                       (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)) (by simp)) u hu v)
           intro t
           filter_upwards [translation_ae (t•v) u,
             (measurePreserving_add_right (volume : Measure Space) (t•v)).quasiMeasurePreserving.ae
               (representative_ae u hu)] with x h₁ h₂
           exact h₁.trans h₂))) x).symm

end EulerMeanSmoothRepresentative
