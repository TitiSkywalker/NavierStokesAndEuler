module

public import Euler.GevreyCompositionLp
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Finset

@[expose] public section

/-! The L² composition estimate over an arbitrary measure space.  This
version allows the base to be a periodic cylinder while the derivatives
are tensors on its Euclidean cover.  The output is the literal finite
Taylor composition of the given jets. -/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace EulerGevreyJetCompositionLp
open scoped BigOperators ENNReal

open EulerGevreyComposition EulerGevreyCompositionLp

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Outer tensors are transported in L² by the actual measure-preserving
map; only the positive inner tensors use uniform bounds. -/
theorem composition_memLp_and_bound
    μ φ (hφ : MeasurePreserving φ μ μ)
    (P : X → FormalMultilinearSeries ℝ E E) (Q : X → FormalMultilinearSeries ℝ E F)
    n
    (hcomp : AEStronglyMeasurable (fun x => (Q (φ x)).taylorComp (P x) n) μ)
    A B R S (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hQLp : ∀ j ≤ n, MemLp (Q · j) 2 μ)
    (hQ : ∀ j ≤ n, (eLpNorm (Q · j) 2 μ).toReal ≤ A*S^j*(j.factorial : ℝ)^2)
    (hP : ∀ j, 0 < j → j ≤ n → ∀ x, ‖P x j‖ ≤ B*R^j*(j.factorial : ℝ)^2) :
    MemLp (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ ∧
      (eLpNorm (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ).toReal ≤
        A*(R*(B*S+2))^n*(n.factorial : ℝ)^2 := by
  let H : OrderedFinpartition n → X → ℝ := fun c x =>
    innerPartitionBound B R c*‖Q (φ x) c.length‖
  have hC (c : OrderedFinpartition n) : MemLp (H c) 2 μ :=
    (((hQLp c.length c.length_le).norm).comp_measurePreserving hφ).const_mul _
  have hE (x : X) : ‖(Q (φ x)).taylorComp (P x) n‖ ≤ ∑ c, H c x :=
    (fun P Q
   (hP : ∀ j, 0 < j → j ≤ n → ‖P j‖ ≤ B*R^j*(j.factorial : ℝ)^2) ↦ show ‖Q.taylorComp P n‖ ≤ ∑ c, innerPartitionBound B R c*‖Q c.length‖ by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro c _
        calc
          _ ≤ ‖Q c.length‖*∏ i, ‖P (c.partSize i)‖ := c.norm_compAlongOrderedFinpartition_le _ _
          _ ≤ ‖Q c.length‖*innerPartitionBound B R c := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact prod_le_prod (fun i _ => norm_nonneg _)
              (fun i _ => hP _ (c.partSize_pos i) (c.partSize_le i))
          _ = _ := mul_comm _ _) (P x) (Q (φ x)) (fun j hj hjn => hP j hj hjn x)
  refine ⟨(show MemLp (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ by
      apply (memLp_finsetSum _ (fun c _ => hC c) : MemLp (∑ c : OrderedFinpartition n, H c ·) 2 μ).of_le hcomp
      filter_upwards [] with x
      rw [Real.norm_of_nonneg (sum_nonneg (fun c _ => (fun c x ↦ (mul_nonneg (innerPartitionBound_nonneg B R hB hR c) (norm_nonneg _) : 0 ≤ H c x)) c x))]
      exact hE x),?_⟩
  have hD := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.2 (fun c _ => (hC c).eLpNorm_ne_top)) (show eLpNorm (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ ≤
      ∑ c, eLpNorm (H c) 2 μ by
        apply (eLpNorm_mono_ae_real (Filter.Eventually.of_forall hE)).trans
        rw [(show (∑ c : OrderedFinpartition n, H c ·) = ∑ c, H c by
            funext x
            simp [Finset.sum_apply])]
        exact (eLpNorm_sum_le
            (fun c (_ : c ∈ (univ : Finset (OrderedFinpartition n))) => (hC c).aestronglyMeasurable)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
  rw [ENNReal.toReal_sum (fun c _ => (hC c).eLpNorm_ne_top)] at hD
  simp_rw [(fun c ↦ show (eLpNorm (H c) 2 μ).toReal = innerPartitionBound B R c*
        (eLpNorm (Q · c.length) 2 μ).toReal by
      have hF : H c = innerPartitionBound B R c • ((‖Q · c.length‖) ∘ φ) := rfl
      rw [hF, eLpNorm_const_smul,
        eLpNorm_comp_measurePreserving (hQLp c.length c.length_le).aestronglyMeasurable.norm hφ,
        eLpNorm_norm, ENNReal.toReal_mul, toReal_enorm,
        Real.norm_of_nonneg (innerPartitionBound_nonneg B R hB hR c)])] at hD
  calc
    _ ≤ ∑ c, innerPartitionBound B R c*
        (eLpNorm (Q · c.length) 2 μ).toReal := hD
    _ ≤ ∑ c, innerPartitionBound B R c*
        (A*S^c.length*(c.length.factorial : ℝ)^2) := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (hQ c.length c.length_le) (innerPartitionBound_nonneg B R hB hR c)
    _ = A*R^n*partitionSum n (B*S) := by
      rw [partitionSum, mul_sum]
      apply sum_congr rfl
      intro c _
      rw [mul_comm]
      exact partition_bound_factorization c A B R S
    _ ≤ A*R^n*((B*S+2)^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (partitionSum_le n (B*S) (mul_nonneg hB hS))
        (mul_nonneg hA (pow_nonneg hR n))
    _ = _ := by rw [mul_pow]; ring

end EulerGevreyJetCompositionLp
