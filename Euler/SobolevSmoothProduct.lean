module

public import Euler.GeneralRealCylinderAlgebra
public import Euler.SobolevProductJet
public import Aesop.BuiltinRules
public import Init.BinderPredicates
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
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
open Fintype

@[expose] public section

/-! The genuine smooth product bound expressed in the complete cylinder Sobolev norm. -/

noncomputable section

namespace EulerSobolevL2Product

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSpatialSobolevInverse EulerStrongSmoothJet EulerVectorCylinder
  EulerMetricTransport EulerGeneralCylinderAlgebra
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The derivative sum of a complete Sobolev element agrees with its smooth representative. -/
theorem sumNorm_eq_classical {q} (u : SobolevSpace period q)
    f
    (hrep : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    sumNorm period u = liftSobolevNorm period q f := by grind [sumNorm_eq_jet, jet_sobolevNorm_eq]

/-- Actual pointwise multiplication has the same representative at every Sobolev order. -/
theorem scalarProduct_of_value_eq {p q} hp hq
    L (u : SobolevSpace period p) (w : SobolevSpace period q)
    (he : value period u = value period w) v :
    scalarProduct period hp L u v = scalarProduct period hq L w v := by
  apply Lp.ext
  filter_upwards [scalarProduct_ae period hp L u v, scalarProduct_ae period hq L w v] with x h1 h2
  rw [h1, h2, he]

/-- A fixed Sobolev-order algebra constant for the complete-array norm. -/
def sobolevProductConstant (q : ℕ) : ℝ :=
  (3 * algebraConstant period q) * (card (SobolevWord q) : ℝ)^2

theorem sobolevProductConstant_nonneg q : 0 ≤ sobolevProductConstant period q :=
  mul_nonneg (mul_nonneg (by norm_num) (algebraConstant_nonneg period q)) (sq_nonneg _)

/-- Exact smooth product representative of the actual strong product jet. -/
theorem productHighLow_representative {q} L
    u (v : SobolevSpace period q)
    f g
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    (value period (productHighLow period L u v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      (fun x => L (f x) • g x) := by
  rw [productHighLow_value]
  filter_upwards [scalarProduct_ae period (le_refl 3) L
    (restrictOperator period (by omega : 3 ≤ q+3) u) (value period v), hu, hv] with x h1 h2 h3
  exact h1.trans (by rw [value_restrictOperator, h2, h3])

/-- The actual product jet satisfies the low-order algebra bound whenever the inputs are smooth. -/
theorem productHighLow_bound_smooth {q} (hq : 6 ≤ q)
    L (hL : ‖L‖ ≤ 1)
    u v
    f g
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ‖productHighLow period L u v‖ ≤ sobolevProductConstant period q *
      ‖restrictOperator period (by omega : q ≤ q+3) u‖ * ‖v‖ := by
  let U : SobolevSpace period q := restrictOperator period (by omega : q ≤ q+3) u
  have hU : (value period U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f := hu
  have hfL : ∀ j ≤ q, ∀ w, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period) :=
    fun j hj w => jet_classical_memLp period hj (value period U) (toJet period U) w f hU hf
  have hN := norm_le_sumNorm period (productHighLow period L u v)
  simp only [sumNorm_eq_classical period _ _ (productHighLow_representative period L u v f g hu hv) (fun x => (postcomp_smooth period L f hf x).smul (hg x) : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x => L (f x) • g x) x))] at hN
  have hA : 0 ≤ 3 * algebraConstant period q := mul_nonneg (by norm_num) (algebraConstant_nonneg period q)
  calc
    ‖productHighLow period L u v‖ ≤ liftSobolevNorm period q (fun x => L (f x) • g x) := hN
    _ ≤ (3 * algebraConstant period q) * liftSobolevNorm period q (L ∘ f) * liftSobolevNorm period q g := (cylinder_Hq_scalar_vector_product period hq 3 (L ∘ f) g
        (postcomp_smooth period L f hf) hg (fun j hj w => postcomp_word_memLp period hj L f hf hfL w) (fun j hj w => jet_classical_memLp period hj (value period v) (toJet period v) w g hv hg : ∀ j ≤ q, ∀ w, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)))
    _ ≤ (3 * algebraConstant period q) * liftSobolevNorm period q f * liftSobolevNorm period q g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (postcomp_sobolevNorm_le period q L hL f hf hfL) hA) (liftSobolevNorm_nonneg period q g)
    _ ≤ (3 * algebraConstant period q) * ((card (SobolevWord q) : ℝ) * ‖U‖) *
        ((card (SobolevWord q) : ℝ) * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (show liftSobolevNorm period q f ≤ (card (SobolevWord q) : ℝ) * ‖U‖ by
          rw [← sumNorm_eq_classical period U f hU hf]
          exact sumNorm_le_card_norm period U) hA) (show liftSobolevNorm period q g ≤ (card (SobolevWord q) : ℝ) * ‖v‖ by
          rw [← sumNorm_eq_classical period v g hv hg]
          exact sumNorm_le_card_norm period v) (liftSobolevNorm_nonneg period q g)
        (mul_nonneg hA (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg U)))
    _ = sobolevProductConstant period q * ‖U‖ * ‖v‖ := by unfold sobolevProductConstant; ring

/-- Exact product difference decomposition. -/
theorem productHighLow_sub {q} L
    u w (v z : SobolevSpace period q) :
    productHighLow period L u v - productHighLow period L w z =
      productHighLow period L (u-w) v + productHighLow period L w (v-z) := by
  apply value_injective period
  change value period (productHighLow period L u v) - value period (productHighLow period L w z) =
    value period (productHighLow period L (u-w) v) + value period (productHighLow period L w (v-z))
  simp only [productHighLow_value]
  rw [show value period (v-z) = value period v - value period z from map_sub (valueOperator period q) v z]
  change scalarProductBilinear period (le_refl 3) L _ _ - scalarProductBilinear period (le_refl 3) L _ _ =
    scalarProductBilinear period (le_refl 3) L _ _ + scalarProductBilinear period (le_refl 3) L _ _
  simp only [map_sub, sub_apply]
  abel

end EulerSobolevL2Product
