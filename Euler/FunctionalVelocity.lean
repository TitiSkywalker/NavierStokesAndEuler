module

public import Euler.ExternalTransportCommutator
public import Euler.LiftedTransportComponents
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Finset

@[expose] public section

/-! Actual four-dimensional velocity fields assembled from bounded vector functionals. -/

noncomputable section

namespace EulerFunctionalVelocity

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerH6Nonlinear
open scoped ContDiff ENNReal Topology

/-- Assemble the four actual cylinder-velocity components as a bounded linear map. -/
def velocityMap (L : Fin 4 → Vector3 →L[ℝ] ℝ) : Vector3 →L[ℝ] Domain 4 :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi L)

@[simp] theorem velocityMap_apply L z i :
    velocityMap L z i = L i z := rfl

variable (period : ℝ) [Fact (0 < period)]

/-- Passing from a three-vector to its four lifted velocity coefficients costs only the fixed dimension factor. -/
theorem velocityMap_word_bound q n
    L (hL : ∀ i, ‖L i‖ ≤ 1)
    f
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (velocityMap L ∘ f) ≤ 4 * wordSobolevNorm period q n f := by
  have h := (fun (q n d : ℕ) f
      (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
      (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) ↦ show wordSobolevNorm period q n f ≤ ∑ i, wordSobolevNorm period q n (coordinate d i ∘ f) by
      have h := sum_le_sum (s := (univ : Finset (Fin n → Fin 4))) (fun w _ =>
        vector_sobolevNorm_le_sum_coordinates period d q (iteratedFieldDerivative period w f)
          (iteratedFieldDerivative_smooth period w f hf)
          (fun i j _ a => postcomp_word_memLp period (le_refl j) (coordinate d i)
            (iteratedFieldDerivative period w f) (iteratedFieldDerivative_smooth period w f hf)
            (fun r _ b => word_all_memLp period w f hfL r b) a))
      rw [sum_comm] at h
      apply h.trans_eq
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro w _
      rw [iteratedFieldDerivative_postcomp period (coordinate d i) w f hf]) q n 4 (velocityMap L ∘ f) (postcomp_smooth period (velocityMap L) f hf) (fun j w => postcomp_word_memLp period (le_refl j) (velocityMap L) f hf (fun r _ a => hfL r a) w : ∀ j, ∀ w, MemLp (iteratedFieldDerivative period w (velocityMap L ∘ f)) 2 (liftMeasure period))
  have hc (i : Fin 4) : coordinate 4 i ∘ (velocityMap L ∘ f) = L i ∘ f := rfl
  simp [hc] at h
  exact h.trans ((sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ =>
      wordSobolevNorm_postcomp_le period q n (L i) (hL i) f hf hfL)).trans_eq (by simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]))

end EulerFunctionalVelocity
