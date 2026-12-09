module

public import Euler.CylinderDescentJets
public import Euler.CylinderCoverTensor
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
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
open ENNReal

@[expose] public section

/-! The genuine descended derivative tensors of a smooth cylinder field
lie in cylinder L² whenever its actual coordinate words do. The bound
keeps the ordered-word sum; there is no extra alphabet factor. -/

noncomputable section


namespace EulerCylinderJetLp

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerCylinderCoordinates
  EulerCylinderSobolev EulerCylinderSmoothOrbit EulerCylinderCoverDescent
open scoped ContDiff ENNReal NNReal

variable (P : ℝ) [Fact (0 < P)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem cover_periodic (f : LiftDomain P → V) (c : AddSubgroup.zmultiples P) z :
    f (coveringMap P (z.1,(c : ℝ)+z.2)) = f (coveringMap P z) :=
  congrArg f (EulerCylinderMeasureDescent.coveringMap_deck P c z)

def tensor (f : LiftDomain P → V) (n : ℕ) (q : LiftDomain P) : LiftTangent [×n]→L[ℝ] V :=
  jetSeries P (fun z => f (coveringMap P z)) q n

theorem tensor_norm_le (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) n q :
    ‖tensor P f n q‖ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
      ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖ := by
  simpa [tensor, jetSeries, descend, coveringMap_sectionPoint] using (coverField_tensor_norm_le P n f hf (sectionPoint P q))

theorem tensor_memLp (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) n
    (hLp : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative P w f) 2 (liftMeasure P)) :
    MemLp (tensor P f n) 2 (liftMeasure P) := by
  apply ((memLp_finsetSum _ (fun w _ => (hLp w).norm) : MemLp (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f ·‖)
      2 (liftMeasure P)).const_mul (‖coordinateEquiv.symm.toContinuousLinearMap‖^n)).of_le
    ((descend_continuous P _
        ((coverField_contDiff P f hf).continuous_iteratedFDeriv (by simp))
        (fiber_constant_of_deck P _ (iteratedFDeriv_deck P _ (cover_periodic P f) n)) : Continuous (tensor P f n))).aestronglyMeasurable
  filter_upwards [] with q
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) n)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))]
  exact tensor_norm_le P f hf n q

theorem tensor_eLpNorm_le (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) n
    (hLp : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative P w f) 2 (liftMeasure P)) :
    (eLpNorm (tensor P f n) 2 (liftMeasure P)).toReal ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        ∑ w : Fin n → Fin 4, (eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P)).toReal := by
  let C : ℝ≥0 := ⟨‖coordinateEquiv.symm.toContinuousLinearMap‖^n, pow_nonneg (norm_nonneg _) n⟩
  have hA : eLpNorm (tensor P f n) 2 (liftMeasure P) ≤
      (C : ℝ≥0∞) * eLpNorm
        (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f ·‖) 2 (liftMeasure P) := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    filter_upwards [] with q
    apply NNReal.coe_le_coe.1
    change ‖tensor P f n q‖ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
      ‖∑ w, ‖iteratedFieldDerivative P w f q‖‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    exact tensor_norm_le P f hf n q
  rw [(show (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f ·‖) =
      ∑ w : Fin n → Fin 4, (‖iteratedFieldDerivative P w f ·‖) by
      funext q
      simp [Finset.sum_apply])] at hA
  have hB := eLpNorm_sum_le
    (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) => (hLp w).1.norm)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp [eLpNorm_norm] at hB
  have h := toReal_mono (show (C : ℝ≥0∞) * ∑ w,
      eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P) ≠ ⊤ by
      apply mul_ne_top coe_ne_top
      exact sum_ne_top.2 (fun w _ => (hLp w).eLpNorm_ne_top)) (hA.trans (show (C : ℝ≥0∞) * eLpNorm
      (∑ w, (‖iteratedFieldDerivative P w f ·‖)) 2 (liftMeasure P) ≤
      (C : ℝ≥0∞) * ∑ w,
        eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P) by gcongr))
  rw [toReal_mul, coe_toReal,
    toReal_sum (fun w _ => (hLp w).eLpNorm_ne_top)] at h
  exact h

end EulerCylinderJetLp
