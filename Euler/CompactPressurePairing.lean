module

public import Euler.MeanWeakCurl
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open EuclideanSpace

@[expose] public section

/-! Pressure cancellation against compactly supported solenoidal vector tests.

The scalar pressure needs only ordinary smoothness. In particular, neither
the pressure nor its gradient is assumed to be globally square integrable.
-/

noncomputable section

namespace EulerComparatorPressure

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanPressure
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- An arbitrary smooth scalar pressure cancels against a compact smooth
divergence-free vector test. -/
theorem compact_solenoidal_pressure_pairing_zero φ
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ x, divergence φ x = 0)
    (p : Space → ℝ) (hp : ContDiff ℝ ∞ p) :
    (∫ x, ⟪φ x, gradient p x⟫_ℝ) = 0 := by
  rw [(fun φ
      hφ (hc : HasCompactSupport φ)
      p (hp : ContDiff ℝ ∞ p) ↦ show (∫ x, ⟪φ x, gradient p x⟫_ℝ) = -∫ x, p x * divergence φ x by
      let φi (i : Fin 3) (x : Space) := φ x i
      have hφi (i : Fin 3) : ContDiff ℝ ∞ (φi i) :=
        (proj i : Space →L[ℝ] ℝ).contDiff.comp hφ
      have hci (i : Fin 3) : HasCompactSupport (φi i) :=
        hc.comp_left (g := fun v : Space => v i) rfl
      simp_rw [(fun x ↦ show ⟪φ x, gradient p x⟫_ℝ =
          ∑ i, partialDerivative p i x * φi i x by
          rw [real_inner_comm, inner_gradient_left]
          calc
            fderiv ℝ p x (φ x) =
                fderiv ℝ p x (∑ i, φ x i • single i 1) :=
              congrArg (fderiv ℝ p x) (show ∑ i, φ x i • (single i 1 : Space) = φ x by
                  simpa [basisFun_repr, basisFun_apply] using
                    (basisFun (Fin 3) ℝ).sum_repr (φ x)).symm
            _ = ∑ i, partialDerivative p i x * φi i x := by
              simp [map_sum, map_smul, smul_eq_mul, partialDerivative, φi, mul_comm]), (fun x ↦ show p x * divergence φ x =
          ∑ i, p x * partialDerivative (φi i) i x by
          rw [divergence_eq_coordinate_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          exact (fderiv_coordinate φ x ((hφ.differentiable (by simp)).differentiableAt)
            i (single i 1)).symm)]
      rw [integral_finsetSum _ (fun i _ => (fun i ↦ (((contDiff_partialDerivative p hp i).continuous.mul
          (hφi i).continuous).integrable_of_hasCompactSupport (hci i).mul_left : Integrable (fun x => partialDerivative p i x * φi i x))) i),
        integral_finsetSum _ (fun i _ => (fun i ↦ ((hp.continuous.mul (contDiff_partialDerivative _ (hφi i) i).continuous).integrable_of_hasCompactSupport
            ((hci i).fderiv_apply ℝ (single i 1)).mul_left : Integrable (fun x => p x * partialDerivative (φi i) i x))) i)]
      simp [(fun i ↦ (scalar_test_ibp p (φi i) hp (hφi i) (hci i) i : (∫ x, partialDerivative p i x * φi i x) =
          -∫ x, p x * partialDerivative (φi i) i x)), Finset.sum_neg_distrib]) φ hφ hc p hp]
  simp [hdiv, mul_zero, integral_zero, neg_zero]

end EulerComparatorPressure
