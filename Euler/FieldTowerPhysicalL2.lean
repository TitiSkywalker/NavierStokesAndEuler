module

public import Euler.CylinderPhysicalTensorLp
public import Euler.FieldTowerCanonicalGraph
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Real

@[expose] public section

/-! Canonical spatial fields and all their actual derivative tensors are
in physical L². Their bounds have only explicit polynomial frequency loss. -/

noncomputable section

namespace EulerCylinderPhysicalTensor

open InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderCoordinates

def physicalPhase (P k : ℝ) (m : Vector3) (x : Vector3) : AddCircle P :=
  (k*inner ℝ m x : ℝ)

theorem physicalPhase_continuous P k m :
    Continuous (physicalPhase P k m) :=
  (AddCircle.continuous_mk' P).comp (continuous_const.mul (continuous_const.inner continuous_id))

theorem frequencyFactor_le_linear k (hk : 1 ≤ k) m :
    frequencyFactor k m ≤
      (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖m‖))*k := by
  unfold frequencyFactor
  rw [abs_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_left (by linarith : 1+k*‖m‖ ≤ (1+‖m‖)*k)
      (norm_nonneg coordinateEquiv.symm.toContinuousLinearMap)).trans_eq (mul_assoc _ _ _).symm

end EulerCylinderPhysicalTensor

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev
  EulerMetricTransport EulerCylinderPhysicalTensor EulerGraphPressurePotential
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)
  (k : ℝ) (m : Vector3)

def physicalPointField (t : Icc (0 : ℝ) T) : Vector3 → Vector3 :=
  physicalField P k m (A.pointField t)

theorem physicalPointField_smooth t :
    ContDiff ℝ ∞ (A.physicalPointField k m t) :=
  physicalField_contDiff P k m (A.pointField t) (A.pointField_smooth t)

theorem physicalTensor_memLp n t :
    MemLp (iteratedFDeriv ℝ n (A.physicalPointField k m t)) 2 volume :=
  EulerCylinderPhysicalTensor.physicalTensor_memLp P k m (A.pointField t) (A.pointField_smooth t) n
    (A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n · t)
    (A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n · t)

def physicalTensorValue (n : ℕ) (t : Icc (0 : ℝ) T) :
    Lp (Vector3 [×n]→L[ℝ] Vector3) 2 (volume : Measure Vector3) :=
  physicalTensorLp P k m (A.pointField t) (A.pointField_smooth t) n
    (A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n · t)
    (A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n · t)

theorem physicalTensorValue_ae n t :
    (A.physicalTensorValue k m n t : Vector3 → (Vector3 [×n]→L[ℝ] Vector3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (A.physicalPointField k m t) :=
  physicalTensorLp_ae P k m (A.pointField t) (A.pointField_smooth t) n _ _

theorem physicalTensorValue_norm_le n t :
    ‖A.physicalTensorValue k m n t‖ ≤ frequencyFactor k m^n * (4 : ℝ)^n *
      sqrt (2/P+2*P)*‖A.realization (n+1) t‖ := by
  let θ := physicalPhase P k m
  have hθ := physicalPhase_continuous P k m
  have hP : 0 < P := Fact.out
  exact ((physicalTensorLp_norm_le P k m (A.pointField t) (A.pointField_smooth t) n
      (A.canonicalGraphWordPath θ hθ n · t)
      (A.canonicalGraphWordPath_ae θ hθ n · t)).trans (mul_le_mul_of_nonneg_left (show (∑ w, ‖A.canonicalGraphWordPath θ hθ n w t‖) ≤
      (4 : ℝ)^n*(sqrt (2/P+2*P)*‖A.realization (n+1) t‖) by
      simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using (Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) => (fun w ↦ show ‖A.canonicalGraphWordPath θ hθ n w t‖ ≤
              sqrt (2/P+2*P)*‖A.realization (n+1) t‖ by
            simpa [sqrt_mul (show 0 ≤ 2/P+2*P by positivity),sqrt_sq_eq_abs,abs_norm] using (le_sqrt_of_sq_le (A.canonicalGraphWordPath_norm_sq_le θ hθ n w t))) w)))
    (pow_nonneg (frequencyFactor_nonneg k m) n))).trans_eq (by ring)

end EulerAllOrderCorrectionData.FieldTower
