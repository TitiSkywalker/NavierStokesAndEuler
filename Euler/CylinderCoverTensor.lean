module

public import Euler.CylinderCoveringDerivative
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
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
open ContinuousLinearEquiv

@[expose] public section

/-! Exact coordinate words and tensor norm bounds for the real periodic
cover of a smooth cylinder field. -/

noncomputable section


namespace EulerCylinderSmoothOrbit

open EulerLiftedGradientSpace EulerMetricTransport EulerCylinderCoordinates
  EulerCylinderSobolev EulerSobolevDerivativeNorm
open scoped ContDiff

variable (P : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem coverField_word {n} w (f : LiftDomain P → V)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) x :
    iteratedFieldDerivative P w f (coveringMap P x) =
      iteratedFDeriv ℝ n (fun y => f (coveringMap P y)) x
        (fun i => standardDirection (w i)) := by
  have he := euclideanLift_iteratedFieldDerivative P w f hf 0 (coordinateEquiv.symm x)
  have hd := coordinateEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right
    (coverField_contDiff P f hf) (coordinateEquiv.symm x) (show (n : ℕ∞) ≤ ∞ by simp)
  rw [(show ((fun z => f (z.1, (z.2 : AddCircle P))) ∘
      coordinateEquiv.toContinuousLinearMap) = euclideanLift P f 0 by
      rw [coverField_eq_local]
      rfl)] at hd
  simp only [coe_coe] at hd
  rw [hd] at he
  simpa only [euclideanLift, Function.comp_apply, localFieldLift,
    apply_symm_apply, Prod.fst_zero, Prod.snd_zero, zero_add,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    coe_coe, standardDirection, coveringMap] using he

theorem coverField_tensor_norm_le n (f : LiftDomain P → V)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) x :
    ‖iteratedFDeriv ℝ n (fun y => f (coveringMap P y)) x‖ ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f (coveringMap P x)‖ := by
  have ht := euclideanLift_tensor_norm_le P n f hf 0 (coordinateEquiv.symm x)
  simp_rw [(fun (w : Fin n → Fin 4) ↦ show euclideanLift P (iteratedFieldDerivative P w f) 0 (coordinateEquiv.symm x) =
        iteratedFieldDerivative P w f (coveringMap P x) by
      simp [euclideanLift, Function.comp_apply, localFieldLift,
        Prod.fst_zero, Prod.snd_zero, zero_add]
      rfl)] at ht
  rw [(fun f ↦ show (fun x => f (coveringMap P x)) =
        euclideanLift P f 0 ∘ coordinateEquiv.symm.toContinuousLinearMap by
      funext x
      simp [Function.comp_apply, euclideanLift, localFieldLift,
        coe_coe, Prod.fst_zero, Prod.snd_zero, zero_add]
      rfl),
    coordinateEquiv.symm.toContinuousLinearMap.iteratedFDeriv_comp_right
      (euclideanLift_smooth P f hf 0) x (by simp)]
  have hc := (iteratedFDeriv ℝ n (euclideanLift P f 0) (coordinateEquiv.symm x)).norm_compContinuousLinearMap_le
    (fun _ => coordinateEquiv.symm.toContinuousLinearMap)
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_right ht (pow_nonneg (norm_nonneg _) n)).trans_eq
    (mul_comm _ _))

end EulerCylinderSmoothOrbit
