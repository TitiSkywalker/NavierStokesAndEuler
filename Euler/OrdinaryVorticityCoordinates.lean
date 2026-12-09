module

public import Euler.OrdinaryEulerVorticity
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.MeanVectorIdentities

@[expose] public section

/-! Scalar components of genuine smooth velocity and vorticity fields,
their exact elliptic identity, and a fixed coordinate operator bound. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap Laplacian
  EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerVectorCalculus EulerMeanCutoffCurl EulerMeanVectorIdentities Finset
open scoped ContDiff

def componentField (A : SmoothL2Field Space) (j : Fin 3) : SmoothL2Field ℝ :=
  mapField (EuclideanSpace.proj j) A

@[simp] theorem componentField_apply A j x :
    (componentField A j).field x=A.field x j := rfl

theorem componentField_toLp_norm A j :
    ‖(componentField A j).toLp‖ ≤ ‖A.toLp‖ :=
  (mapField_norm_le (EuclideanSpace.proj j : Space →L[ℝ] ℝ) A).trans
    ((mul_le_mul_of_nonneg_right (norm_coordinate_le j) (norm_nonneg _)).trans_eq (one_mul _))

theorem componentField_jetLp_norm A j n :
    ‖(componentField A j).jetLp n‖ ≤ ‖A.jetLp n‖ := by
  change ‖(mapField (EuclideanSpace.proj j) A).jetLp n‖ ≤ _
  simp only [jetLp_mapField]
  exact ((jetPostcompose (EuclideanSpace.proj j : Space →L[ℝ] ℝ) n).norm_compLp_le (A.jetLp n)).trans
    ((mul_le_mul_of_nonneg_right (show ‖jetPostcompose (EuclideanSpace.proj j : Space →L[ℝ] ℝ) n‖ ≤ 1 by
        apply opNorm_le_bound _ zero_le_one
        intro F
        change ‖(EuclideanSpace.proj j).compContinuousMultilinearMap F‖ ≤ 1*‖F‖
        exact ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).norm_compContinuousMultilinearMap_le F).trans
          (mul_le_mul_of_nonneg_right (norm_coordinate_le j) (norm_nonneg _))) (norm_nonneg _)).trans_eq (one_mul _))

theorem componentField_partial A j i x :
    partialDerivative (componentField A j).field i x=(fderiv ℝ A.field x (axis i)) j :=
  fderiv_coordinate A.field x (A.smooth.differentiable (by simp) x) j (axis i)

theorem componentField_laplacian A
    (hdiv : ∀ x, divergence A.field x=0) j x :
    Δ (componentField A j).field x=
      partialDerivative (componentField (vorticityField A) (j+1)).field (j+2) x-
        partialDerivative (componentField (vorticityField A) (j+2)).field (j+1) x := by
  have hc := congrArg (fun y => y j) (congrFun (vectorCurl_vectorCurl A.field A.smooth) x)
  change (vectorCurl (vectorCurl A.field) x) j=(_root_.gradient (divergence A.field) x-Δ A.field x) j at hc
  rw [(show _root_.gradient (divergence A.field) x=0 by
      rw [show divergence A.field=(fun _ => (0 : ℝ)) from funext hdiv]
      exact gradient_fun_const x 0),zero_sub,PiLp.neg_apply,vector_laplacian_coordinate A.field A.smooth x j] at hc
  have hv (i : Fin 3) : (componentField (vorticityField A) i).field=
      fun y => vectorCurl A.field y i := by
    funext y
    rw [componentField_apply,vorticityField_apply]
  rw [hv (j+1),hv (j+2)]
  change Δ (A.field · j) x=_
  change partialDerivative (vectorCurl A.field · (j+2)) (j+1) x-
      partialDerivative (vectorCurl A.field · (j+1)) (j+2) x=
        -(Δ (A.field · j) x) at hc
  linarith

theorem operator_norm_le_of_entries (L : Space →L[ℝ] Space) K (hK : 0 ≤ K)
    (hentries : ∀ i j, ‖(L (axis i)) j‖ ≤ K) : ‖L‖ ≤ 9*K := by
  apply opNorm_le_bound _ (mul_nonneg (by norm_num) hK)
  intro v
  rw [(show L v=∑ i, (v i) • L (axis i) by
      calc
        L v=L (∑ i, (v i) • axis i) := congrArg L (show (∑ i, (v i) • axis i)=v by
            ext j
            simp [axis,Pi.single_apply]).symm
        _ = _ := by simp [map_sum,map_smul])]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i, ‖v‖*(3*K) := by
      apply sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) ((fun i ↦ show ‖L (axis i)‖ ≤ 3*K by
          apply (EulerMeanCutoffCurl.norm_le_sum_coordinates _).trans
          calc
            _ ≤ ∑ _j, K := sum_le_sum (fun j _ => hentries i j)
            _ = _ := by simp) i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end EulerOrdinarySobolev
