module

public import Euler.MixedWordProduct
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Balancing
open Fin

@[expose] public section

/-! The actual base Sobolev transport commutator with no uncontrolled extra derivative. -/

noncomputable section

namespace EulerBaseTransportCommutator

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerGeneralCylinderAlgebra EulerH6Nonlinear
  EulerMixedH5Product
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The sum of H⁵ norms of the four actual first derivatives. -/
def gradientFiveNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) : ℝ :=
  ∑ i, liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f)

theorem gradientFiveNorm_nonneg {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) : 0 ≤ gradientFiveNorm period f :=
  Finset.sum_nonneg fun _ _ => liftSobolevNorm_nonneg period 5 _

/-- The literal differential commutator D^w(fg)−f D^w g. -/
def scalarCommutator {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3) : LiftDomain period → Vector3 :=
  iteratedFieldDerivative period w (fun x => f x • g x) -
    (fun x => f x • iteratedFieldDerivative period w g x)

omit [Fact (0 < period)] in
/-- Exact commutator recurrence isolates one actual derivative of the scalar coefficient. -/
theorem scalarCommutator_recurrence {n} w
    f g
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    scalarCommutator period w f g =
      iteratedFieldDerivative period (init w)
        (fun x => fieldDerivative period (standardDirection (w (last n))) f x • g x) +
      scalarCommutator period (init w) f (fieldDerivative period (standardDirection (w (last n))) g) := by
  unfold scalarCommutator
  rw [word_init_last period w, fieldDerivative_smul period _ f g hf hg]
  have hB : ∀ x, ContDiff ℝ ∞ (localFieldLift period
      (fun x => fieldDerivative period (standardDirection (w (last n))) f x • g x) x) :=
    fun x => (fieldDerivative_smooth period _ f hf x).smul (hg x)
  have hA : ∀ x, ContDiff ℝ ∞ (localFieldLift period
      (fun x => f x • fieldDerivative period (standardDirection (w (last n))) g x) x) :=
    fun x => (hf x).smul (fieldDerivative_smooth period _ g hg x)
  rw [word_add period (init w) _ _ hB hA, word_init_last period w g]
  funext x
  simp [Pi.add_apply, Pi.sub_apply]
  abel

/-- The commutator cancels its apparent highest derivative before the L² estimate is applied. -/
theorem mixed_scalarCommutator_bound {n l} (hnl : n+l ≤ 6)
    (w : Fin n → Fin 4) (v : Fin l → Fin 4)
    f g
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 6, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    MemLp (scalarCommutator period w f (iteratedFieldDerivative period v g)) 2 (liftMeasure period) ∧
    (eLpNorm (scalarCommutator period w f (iteratedFieldDerivative period v g)) 2 (liftMeasure period)).toReal ≤
      ((2 : ℝ)^n-1) * mixedConstant period * gradientFiveNorm period f * liftSobolevNorm period 5 g := by
  induction n generalizing l with
  | zero => simp [scalarCommutator, iteratedFieldDerivative_zero]
  | succ n ih =>
    let i := w (last n)
    rw [scalarCommutator_recurrence period w f _ hf (iteratedFieldDerivative_smooth period v g hg)]
    have h1 := mixed_outer_product_bound period (by omega : n+0+l ≤ 5) (init w) elim0 v
      (fieldDerivative period (standardDirection i) f) g (fieldDerivative_smooth period _ f hf) hg
      ((fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : LiftDomain period → F)
        (hfL : ∀ j ≤ 6, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
        i ↦ show ∀ j ≤ 5, ∀ w,
          MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) f)) 2 (liftMeasure period) by
          intro j hj w
          exact word_memLp period (by omega : 1+j ≤ 6) w (fun _ => i) f hfL) f hfL i) hgL
    have h2 := ih (by omega : n+(l+1) ≤ 6) (init w) (cons i v)
    refine ⟨h1.1.add h2.1, ?_⟩
    exact (fieldL2_add_le period _ _ h1.1 h2.1).trans ((add_le_add (h1.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : LiftDomain period → F) i ↦ ((Finset.single_le_sum (f := fun j => liftSobolevNorm period 5 (fieldDerivative period (standardDirection j) f))
            (fun j _ => liftSobolevNorm_nonneg period 5 (fieldDerivative period (standardDirection j) f)) (Finset.mem_univ i)) : liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f) ≤ gradientFiveNorm period f)) f i)
          (mul_nonneg (pow_nonneg (by norm_num) n) (mixedConstant_nonneg period)))
        (liftSobolevNorm_nonneg period 5 g)) : (eLpNorm (iteratedFieldDerivative period (init w)
        (fun x => fieldDerivative period (standardDirection i) f x • iteratedFieldDerivative period v g x))
        2 (liftMeasure period)).toReal ≤ (2 : ℝ)^n * mixedConstant period * gradientFiveNorm period f * liftSobolevNorm period 5 g) h2.2).trans_eq (by rw [pow_succ]; ring))

/-- The actual base commutator through six derivatives has the source's H⁵×H⁵ bound. -/
theorem scalarCommutator_bound {n} (hn : n ≤ 6) (w : Fin n → Fin 4)
    f g
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 6, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    MemLp (scalarCommutator period w f g) 2 (liftMeasure period) ∧
    (eLpNorm (scalarCommutator period w f g) 2 (liftMeasure period)).toReal ≤
      ((2 : ℝ)^n-1) * mixedConstant period * gradientFiveNorm period f * liftSobolevNorm period 5 g := mixed_scalarCommutator_bound period (by omega : n+0 ≤ 6) w elim0 f g hf hg hfL hgL

end EulerBaseTransportCommutator
