module

public import Euler.H6TransportSource
public import Euler.BaseTransportCommutator
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Actual fixed-H⁶ external scalar multiplication commutators with positive-order binomial bounds. -/

noncomputable section

namespace EulerExternalScalarCommutator

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerH6Nonlinear EulerBaseTransportCommutator
  EulerJetProductBounds EulerSpatialSobolevInverse
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

section Subtraction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
theorem fieldDerivative_sub a (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    fieldDerivative period a (f-g) = fieldDerivative period a f-fieldDerivative period a g := by
  funext x
  exact congrArg (fun A => A a) ((((hf x).differentiable (by simp)) 0).hasFDerivAt.sub (((hg x).differentiable (by simp)) 0).hasFDerivAt).fderiv

omit [Fact (0 < period)] in
theorem word_sub {n} (w : Fin n → Fin 4) (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    iteratedFieldDerivative period w (f-g) = iteratedFieldDerivative period w f-iteratedFieldDerivative period w g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w), fieldDerivative_sub period _ _ _
      (iteratedFieldDerivative_smooth period _ f hf) (iteratedFieldDerivative_smooth period _ g hg)]
    rfl

end Subtraction

omit [Fact (0 < period)] in
theorem scalarCommutator_smooth {n} (w : Fin n → Fin 4)
    f g
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (scalarCommutator period w f g) x) :=
  fun x => (iteratedFieldDerivative_smooth period w (fun x => f x • g x) (fun y => (hf y).smul (hg y)) x).sub
    ((hf x).smul (iteratedFieldDerivative_smooth period w g hg x))

theorem scalarCommutator_all_memLp {n} (w : Fin n → Fin 4)
    f g
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u (scalarCommutator period w f g)) 2 (liftMeasure period) := by
  intro j u
  simp only [scalarCommutator, word_sub period u (iteratedFieldDerivative period w (fun x => f x • g x)) (fun x => f x • iteratedFieldDerivative period w g x) (iteratedFieldDerivative_smooth period w (fun x => f x • g x) (fun x => (hf x).smul (hg x))) (fun x => (hf x).smul (iteratedFieldDerivative_smooth period w g hg x))]
  exact (word_all_memLp period w _ (product_all_memLp period 3 f g hf hg hfL hgL) j u).sub
    (product_all_memLp period 3 f _ hf (iteratedFieldDerivative_smooth period w g hg) hfL
      (word_all_memLp period w g hgL) j u)

/-- Sum of actual H⁶ norms of external commutators at one order. -/
def commutatorH6Norm (n : ℕ) (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3) : ℝ :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm period 6 (scalarCommutator period w f g)

@[simp] theorem commutatorH6Norm_zero f g :
    commutatorH6Norm period 0 f g = 0 := by
  simp [commutatorH6Norm, scalarCommutator, liftSobolevNorm, word_zero]

/-- The actual external commutator has exactly the positive-coefficient-order binomial convolution. -/
theorem commutatorH6Norm_bound n f g
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    commutatorH6Norm period n f g ≤ productConstant period 3 *
      commutatorConvolution (wordSobolevNorm period 6 · f) (wordSobolevNorm period 6 · g) n := by
  induction n generalizing f g with
  | zero => simp [commutatorConvolution_eq_sum]
  | succ n ih =>
    apply ((show commutatorH6Norm period (n+1) f g ≤ ∑ i,
     (wordSobolevNorm period 6 n (fun x => fieldDerivative period (standardDirection i) f x • g x) +
     commutatorH6Norm period n f (fieldDerivative period (standardDirection i) g)) by
        rw [commutatorH6Norm, sum_word_snoc]
        apply sum_le_sum
        intro i _
        rw [wordSobolevNorm, commutatorH6Norm, ← sum_add_distrib]
        apply sum_le_sum
        intro w _
        rw [scalarCommutator_recurrence period _ f g hf hg]
        simp [Fin.init_snoc, (show (Fin.snoc (α := fun _ => Fin 4) w i) (Fin.last n) = i by simp)]
        have hdf := fieldDerivative_smooth period (standardDirection i) f hf
        have hdg := fieldDerivative_smooth period (standardDirection i) g hg
        exact sobolev_add_le period 6 _ _
          (iteratedFieldDerivative_smooth period w _ (fun x => (hdf x).smul (hg x)))
          (scalarCommutator_smooth period w f _ hf hdg)
          (fun j _ u => word_all_memLp period w _ (product_all_memLp period 3 _ g hdf hg (derivative_all_memLp period f hfL i) hgL) j u)
          (fun j _ u => scalarCommutator_all_memLp period w f _ hf hdg hfL (derivative_all_memLp period g hgL i) j u))).trans
    calc
      _ ≤ ∑ i, (productConstant period 3 * leibnizConvolution
          (wordSobolevNorm period 6 · (fieldDerivative period (standardDirection i) f))
          (wordSobolevNorm period 6 · g) n + productConstant period 3 * commutatorConvolution
          (wordSobolevNorm period 6 · f)
          (wordSobolevNorm period 6 · (fieldDerivative period (standardDirection i) g)) n) := by
        apply sum_le_sum
        intro i _
        exact add_le_add (product_wordSobolevNorm_bound period 3 n _ g
          (fieldDerivative_smooth period _ f hf) hg (derivative_all_memLp period f hfL i) hgL)
          (ih f _ hf (fieldDerivative_smooth period _ g hg) hfL (derivative_all_memLp period g hgL i))
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum,
          sum_leibnizConvolution_left, sum_commutatorConvolution_right, commutatorConvolution_succ]
        simp_rw [← wordSobolevNorm_succ]
        ring

end EulerExternalScalarCommutator
