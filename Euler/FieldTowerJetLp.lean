module

public import Euler.CylinderJetLp
public import Euler.FieldTowerSmoothTimeField
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Descended derivative tensors of a coherent Sobolev field tower have
their actual cylinder L² bounds. The estimate selects a summand of the
weighted H6 norm and has no loss depending on the derivative order. -/

noncomputable section


namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory Finset EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderSobolevSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerStrongSmoothJet EulerSobolevGevreyOperators EulerH6Pressure EulerPacketWeights
  EulerCylinderCoordinates EulerCylinderJetLp EulerCylinderCoverDescent EulerJetProductBounds
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

theorem pointField_word_ae s n (hn : n ≤ s) (w : Fin n → Fin 4)
    t :
    ((toJet P (A.realization s t)).word w : LiftDomain P → Vector3) =ᵐ[liftMeasure P]
      iteratedFieldDerivative P w (A.pointField t) := by simp_all [A.value_eq, jet_word_ae, A.pointField_ae, A.pointField_smooth]

theorem pointField_word_memLp n (w : Fin n → Fin 4) t :
    MemLp (iteratedFieldDerivative P w (A.pointField t)) 2 (liftMeasure P) :=
  (Lp.memLp ((toJet P (A.realization n t)).word w)).ae_eq
    (A.pointField_word_ae n n le_rfl w t)

theorem coverTensor_memLp n t :
    MemLp (tensor P (A.pointField t) n) 2 (liftMeasure P) := by simp [tensor_memLp, A.pointField_smooth, A.pointField_word_memLp]

theorem coverTensor_norm_le_level s n (hn : n ≤ s) t :
    (eLpNorm (tensor P (A.pointField t) n) 2 (liftMeasure P)).toReal ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖^n * levelNorm P (toJet P (A.realization s t)) n := by
  simpa [(fun (s n : ℕ) (hn : n ≤ s) w
      t ↦ show (eLpNorm (iteratedFieldDerivative P w (A.pointField t)) 2 (liftMeasure P)).toReal =
        ‖(toJet P (A.realization s t)).word w‖ by rw [Lp.norm_def, eLpNorm_congr_ae (A.pointField_word_ae s n hn w t)]) s n hn, levelNorm_eq_words] using (tensor_eLpNorm_le P (A.pointField t) (A.pointField_smooth t) n
            (A.pointField_word_memLp n · t))

theorem coverTensor_weighted n ρ C (hρ : 0 < ρ)
    t
    (hb : weightedNorm P 6 n ρ (A.realization (n+6) t) ≤ C) :
    (eLpNorm (tensor P (A.pointField t) n) 2 (liftMeasure P)).toReal ≤
      C * (‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹)^n * (n.factorial : ℝ)^2 := by
  let J := toJet P (A.realization (n+6) t)
  apply (A.coverTensor_norm_le_level (n+6) n (by omega) t).trans
  calc
    _ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n * (C / weight ρ n) :=
      mul_le_mul_of_nonneg_left (show levelNorm P J n ≤ C / weight ρ n by
          apply (le_div_iff₀ (weight_pos hρ n)).2
          simpa [mul_comm] using ((mul_le_mul_of_nonneg_left (show levelNorm P J n ≤ blockNorm P J 6 n by
              simpa [blockNorm, Nat.add_zero] using (single_le_sum (s := range (6+1)) (f := fun r => levelNorm P J (n+r))
                  (fun r _ => levelNorm_nonneg J) (show 0 ∈ range (6+1) by norm_num))) (weight_pos hρ n).le).trans ((single_le_sum (s := range (n+1))
              (f := fun j => weight ρ j * blockNorm P J 6 j)
              (fun j _ => mul_nonneg (weight_pos hρ j).le (blockNorm_nonneg J))
              (show n ∈ range (n+1) by simp)).trans hb))) (pow_nonneg (norm_nonneg _) n)
    _ = _ := by rw [weight, div_div_eq_mul_div, mul_pow, inv_pow]; ring

end EulerAllOrderCorrectionData.FieldTower
