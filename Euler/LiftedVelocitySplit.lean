module

public import Euler.SobolevDriftNorm
public import Euler.PacketCylinderFieldAdvection
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Fin

@[expose] public section

/-! The actual four-component transport vector retains the small normal
component separately from its three scaled spatial components. -/

noncomputable section

namespace EulerLiftedVelocitySplit

open MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerMetricTransport EulerSobolevTransport
  EulerFunctionalVelocity EulerVectorCylinder EulerCylinderConstantMap
  EulerCylinderScalarPrimitive EulerPacketCylinderField

def spatialVelocityMap : Space →L[ℝ] EulerSobolev.Domain 4 :=
  velocityMap (cons 0 (fun i => coordinate 3 i))

def normalVelocityMap : Space →L[ℝ] EulerSobolev.Domain 4 :=
  (toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).comp scalarProject

variable (P : ℝ) [Fact (0 < P)]

theorem velocityMap_L2_bound κ (m : Space) (u : LiftL2 P) :
    ‖(velocityMap (velocityComponents κ m)).compLpL 2 (liftMeasure P) u‖ ≤
      3 * |κ| * ‖u‖ + ‖(normalComponentMap m).compLpL 2 (liftMeasure P) u‖ := by
  rw [(fun κ m ↦ show velocityMap (velocityComponents κ m) =
        κ • spatialVelocityMap + normalVelocityMap.comp (normalComponentMap m) by
      apply ext
      intro v
      ext i
      refine cases ?_ (fun j => ?_) i
      · simp [velocityComponents,spatialVelocityMap,normalVelocityMap,
              toSpanSingleton_apply]
      · simp [velocityMap_apply,velocityComponents,spatialVelocityMap,normalVelocityMap,
              toSpanSingleton_apply]),add_compLpL,smul_compLpL,add_apply,smul_apply]
  have he : (normalVelocityMap.comp (normalComponentMap m)).compLpL 2 (liftMeasure P) u =
      normalVelocityMap.compLpL 2 (liftMeasure P)
        ((normalComponentMap m).compLpL 2 (liftMeasure P) u) := congrArg (· u) (map_comp P normalVelocityMap (normalComponentMap m))
  simp only [he]
  calc
    _ ≤ |κ| * ‖spatialVelocityMap.compLpL 2 (liftMeasure P) u‖ +
        ‖normalVelocityMap.compLpL 2 (liftMeasure P)
          ((normalComponentMap m).compLpL 2 (liftMeasure P) u)‖ := by
      simpa [norm_smul,Real.norm_eq_abs] using norm_add_le
        (κ • spatialVelocityMap.compLpL 2 (liftMeasure P) u)
        (normalVelocityMap.compLpL 2 (liftMeasure P)
          ((normalComponentMap m).compLpL 2 (liftMeasure P) u))
    _ ≤ |κ| * (3*‖u‖) + 1*‖(normalComponentMap m).compLpL 2 (liftMeasure P) u‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
              (((spatialVelocityMap.compLpL 2 (liftMeasure P)).le_opNorm u).trans
                (mul_le_mul_of_nonneg_right
                  (spatialVelocityMap.norm_compLpL_le.trans (show ‖spatialVelocityMap‖ ≤ 3 by
                      apply opNorm_le_bound _ (by norm_num)
                      intro z
                      calc
                        ‖spatialVelocityMap z‖ ≤ ∑ i, ‖spatialVelocityMap z i‖ :=
                          EulerSobolevDerivativeNorm.norm_le_sum_coordinates 4 _
                        _ = ∑ i, ‖coordinate 3 i z‖ := by
                          rw [sum_univ_succ]
                          simp [spatialVelocityMap,velocityMap_apply,cons_zero,zero_apply,
                            norm_zero,cons_succ,zero_add]
                        _ ≤ ∑ _i, ‖z‖ := by
                          apply Finset.sum_le_sum
                          intro i _
                          exact ((coordinate 3 i).le_opNorm z).trans
                            ((mul_le_mul_of_nonneg_right (coordinate_norm_le 3 i) (norm_nonneg z)).trans_eq
                              (one_mul _))
                        _ = 3*‖z‖ := by simp)) (norm_nonneg u)))
              (abs_nonneg κ)
      · exact ((normalVelocityMap.compLpL 2 (liftMeasure P)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right
                (normalVelocityMap.norm_compLpL_le.trans (show ‖normalVelocityMap‖ ≤ 1 by
                    calc
                      ‖normalVelocityMap‖ ≤ ‖toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖*
                          ‖scalarProject‖ := opNorm_comp_le _ _
                      _ = 1 := by simp [norm_toSpanSingleton,scalarProject_norm])) (norm_nonneg _))
    _ = _ := by ring

end EulerLiftedVelocitySplit
