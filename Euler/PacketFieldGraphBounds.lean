module

public import Euler.CylinderPhysicalTensor
public import Euler.FieldTowerPointwiseGevrey
public import Euler.PacketFieldSobolev
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Pointwise physical graph bounds for the actual packet fields. The
estimates use the constructed Sobolev tower and its canonical representative. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolev EulerCylinderSmoothOrbit EulerPacketProfileRecursion
  EulerCylinderPhysicalTensor EulerGraphPullback EulerSobolevPointEvaluation
  EulerGevrey EulerMetricTransport EulerCylinderSobolevSpace
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

theorem toFieldTower_pointField_raw t (x : Space) (θ : ℝ) :
    G.toFieldTower.pointField t (x,(θ : AddCircle P)) = raw (t,(x,θ)) := (congrFun (G.toFieldTower.pointField_unique t (pointField P G.path G.orbit t)
      (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t))
      (pointField_ae P G.path G.orbit t)) (x,(θ : AddCircle P))).trans (G.raw_eq t x θ).symm

theorem raw_graph_eq_pointField (t : Icc (0 : ℝ) T) k m :
    (fun x => raw (t,(x,k*inner ℝ m x))) =
      physicalField P k m (G.toFieldTower.pointField t) := by
  funext x
  exact (G.toFieldTower_pointField_raw t x (k*inner ℝ m x)).symm

include G in
theorem raw_graph_contDiff (t : Icc (0 : ℝ) T) k m :
    ContDiff ℝ ∞ (fun x => raw (t,(x,k*inner ℝ m x))) := by simp [G.raw_graph_eq_pointField, physicalField_contDiff, G.toFieldTower.pointField_smooth]

variable {G} {q d : ℕ} {R A : ℝ}

theorem WordBound.pointField_wordSum_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    t n x :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (G.toFieldTower.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*A*majorant R d n := ((G.toFieldTower.pointField_wordSum_le_block (n+q) q n hq le_rfl t x).trans (mul_le_mul_of_nonneg_left
    ((G.toFieldTower_blockNorm_le (n+q) q n le_rfl t).trans (hG n))
    (sobolevEmbeddingConstant_nonneg P 3))).trans_eq (by ring)

theorem WordBound.raw_graph_tensor_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) k m n x :
    ‖iteratedFDeriv ℝ n (fun y => raw (t,(y,k*inner ℝ m y))) x‖ ≤
      frequencyFactor k m^n*(sobolevEmbeddingConstant P 3*A*majorant R d n) := by
  rw [G.raw_graph_eq_pointField]
  exact (physicalTensor_norm_le P k m _ (G.toFieldTower.pointField_smooth t) n x).trans
    (mul_le_mul_of_nonneg_left (hG.pointField_wordSum_le hq t n _)
      (pow_nonneg (frequencyFactor_nonneg k m) n))

theorem WordBound.raw_graph_norm_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) k m x :
    ‖raw (t,(x,k*inner ℝ m x))‖ ≤ sobolevEmbeddingConstant P 3*A := by
  simpa [majorant] using hG.raw_graph_tensor_le hq t k m 0 x

/-- Composing the real graph field with a differentiable inverse map
preserves the amplitude and contributes its actual derivative norm. -/
theorem WordBound.raw_physical_fderiv_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) k m Y
    (x : Space) (hY : DifferentiableAt ℝ Y x) :
    ‖fderiv ℝ (fun y => raw (t,(Y y,k*inner ℝ m (Y y)))) x‖ ≤
      (frequencyFactor k m*(sobolevEmbeddingConstant P 3*A*R))*‖fderiv ℝ Y x‖ := by
  change ‖fderiv ℝ ((fun y => raw (t,(y,k*inner ℝ m y))) ∘ Y) x‖ ≤ _
  rw [fderiv_comp x ((G.raw_graph_contDiff t k m).differentiable (by simp) (Y x)) hY]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (((fun hG hq
      (t : Icc (0 : ℝ) T) k m x ↦ show ‖fderiv ℝ (fun y => raw (t,(y,k*inner ℝ m y))) x‖ ≤
        frequencyFactor k m*(sobolevEmbeddingConstant P 3*A*R) by simpa [majorant] using hG.raw_graph_tensor_le hq t k m 1 x) hG) hq t k m (Y x)) (norm_nonneg _))

end EulerPacketCylinderField.Field
