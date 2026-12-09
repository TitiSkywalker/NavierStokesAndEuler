module

public import Euler.OrdinaryL2Integration
public import Euler.OrdinaryFieldAlgebra
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The exact ordinary transport energy cancellation on noncompact
smooth L² fields. Products and all required pairings are actual L²/L¹ objects. -/

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerVectorCalculus Finset
open scoped ContDiff

theorem advection_inner_zero (A B : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A.field x=0) :
    ⟪(advectionField A B).toLp,B.toLp⟫_ℝ=0 := by
  let a := fun i => mapField (EuclideanSpace.proj i) A
  let c := fun i => scalarProduct ((a i).directionalField (axis i)) B
  have hB := congrArg (fun f => ∑ i, f i) (funext (fun i ↦ ((fun A v ↦ show 2*⟪(scalarProduct A (B.directionalField v)).toLp,B.toLp⟫_ℝ =
      -⟪(scalarProduct (A.directionalField v) B).toLp,B.toLp⟫_ℝ by
         have h := field_directional_inner (scalarProduct A B) B v
         rw [scalarProduct_directional,toLp_addField,inner_add_left,(fun A (B C : SmoothL2Field Space) ↦ show ⟪(scalarProduct A B).toLp,C.toLp⟫_ℝ = ⟪(scalarProduct A C).toLp,B.toLp⟫_ℝ by
             rw [field_inner,field_inner]
             apply integral_congr_ae
             apply Filter.Eventually.of_forall
             intro x
             simp only [scalarProduct_field,real_inner_smul_left]
             rw [real_inner_comm (B.field x) (C.field x)]) A B] at h
         linarith) (a i) (axis i))))
  simp only [← mul_sum,sum_neg_distrib] at hB
  change 2*(∑ i, ⟪(coordinateProduct i A (B.directionalField (axis i))).toLp,B.toLp⟫_ℝ)=
    -(∑ i, ⟪(c i).toLp,B.toLp⟫_ℝ) at hB
  rw [(show (∑ i, ⟪(c i).toLp,B.toLp⟫_ℝ)=0 by
      rw [← sum_inner,← toLp_sumField,(fun (A : SmoothL2Field Space) (hA : A.field=0) ↦ show A.toLp=0 by
          apply Lp.ext
          filter_upwards [A.toLp_ae,Lp.coeFn_zero Space 2 (volume : Measure Space)] with x ha hz
          rw [ha,hA,hz]) _ (show (sumField univ c).field=0 by
              funext x
              simp only [sumField_field,c,scalarProduct_field,← sum_smul]
              rw [(show (∑ i, ((a i).directionalField (axis i)).field x)=0 by
                  simp only [a,(fun A (i : Fin 3) (v x : Space) ↦ show ((mapField (EuclideanSpace.proj i) A).directionalField v).field x =
                    (fderiv ℝ A.field x v) i by
                      change fderiv ℝ (A.field · i) x v=(fderiv ℝ A.field x v) i
                      exact fderiv_coordinate A.field x (A.smooth.differentiable (by simp) x) i v)]
                  simpa only [divergence_eq_coordinate_sum,axis] using hdiv x),zero_smul]
              rfl),inner_zero_left])] at hB
  simp only [advectionField, toLp_sumField, sum_inner]
  linarith

end EulerOrdinarySobolev
