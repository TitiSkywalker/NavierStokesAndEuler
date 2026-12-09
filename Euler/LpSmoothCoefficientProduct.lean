module

public import Euler.LpOperatorField
public import Euler.LpSmoothFieldAlgebra
public import Euler.SmoothCoefficientPathMap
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
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Actual smooth L² multiplication by bounded smooth coefficients

The coefficient derivatives are genuine uniform-norm jets. The product
derivatives are actual Fréchet derivatives, proved square integrable by the
Leibniz estimate. The derivative identity remains a literal function equality.
-/

noncomputable section

namespace EulerLpSmoothCoefficientProduct

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLpTranslation EulerLpTranslation.SmoothL2Field Filter
open scoped ContDiff BoundedContinuousFunction

universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem product_memLp (A : SmoothCoefficientPath K (V →L[ℝ] W)) t
    (f : SmoothL2Field V) n :
    MemLp (iteratedFDeriv ℝ n (fun x => A.field t x (f.field x))) 2 volume := by
  let g : ℕ → Space → ℝ := fun i x =>
    ((n.choose i : ℝ)*‖A.jet i t‖)*‖iteratedFDeriv ℝ (n-i) f.field x‖
  apply (memLp_finsetSum' _ (fun i _ => (fun i ↦ ((f.integrable (n-i)).norm.const_mul _ : MemLp (g i) 2 volume)) i) : MemLp (∑ i ∈ Finset.range (n+1), g i) 2 volume).mono' ((((A.smooth t).clm_apply f.smooth).continuous_iteratedFDeriv (m := n) (by simp)).aestronglyMeasurable : AEStronglyMeasurable
      (iteratedFDeriv ℝ n (fun x => A.field t x (f.field x))) volume)
  apply Eventually.of_forall
  intro x
  apply (norm_iteratedFDeriv_clm_apply (A.smooth t) f.smooth x (by simp : (n : ℕ∞ω) ≤ ∞)).trans
  simp [Finset.sum_apply]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show ‖iteratedFDeriv ℝ i (A.field t : Space → V →L[ℝ] W) x‖ ≤ ‖A.jet i t‖ by
      rw [← A.jet_eq]
      exact (A.jet i t).norm_coe_le_norm x) (Nat.cast_nonneg _)) (norm_nonneg _)

def product (A : SmoothCoefficientPath K (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) : SmoothL2Field W where
  field x := A.field t x (f.field x)
  smooth := (A.smooth t).clm_apply f.smooth
  integrable := product_memLp A t f

@[simp] theorem product_field (A : SmoothCoefficientPath K (V →L[ℝ] W)) t
    f x : (product A t f).field x = A.field t x (f.field x) := rfl

theorem product_toLp (A : SmoothCoefficientPath K (V →L[ℝ] W)) t
    f :
    (product A t f).toLp = EulerLpOperatorField.full volume (A.field t) f.toLp := by
  apply Lp.ext
  filter_upwards [(product A t f).toLp_ae,
    EulerLpOperatorField.full_ae volume (A.field t) f.toLp, f.toLp_ae] with x h₁ h₂ h₃
  exact h₁.trans ((congrArg (A.field t x) h₃).symm.trans h₂.symm)

def leftDerivative (A : SmoothCoefficientPath K (V →L[ℝ] W)) :
    SmoothCoefficientPath K (V →L[ℝ] (Space →L[ℝ] W)) :=
  SmoothCoefficientPath.map (flipₗᵢ ℝ Space V W).toContinuousLinearEquiv.toContinuousLinearMap A.derivative

def rightDerivative (A : SmoothCoefficientPath K (V →L[ℝ] W)) :
    SmoothCoefficientPath K ((Space →L[ℝ] V) →L[ℝ] (Space →L[ℝ] W)) :=
  SmoothCoefficientPath.map (compL ℝ Space V W) A

theorem jetLp_congr (f g : SmoothL2Field V) (h : f.field = g.field) n :
    f.jetLp n = g.jetLp n := by
  apply Lp.ext
  filter_upwards [f.jetLp_ae n, g.jetLp_ae n] with x h₁ h₂
  rw [h₁, h₂, h]

theorem product_derivative_jetLp (A : SmoothCoefficientPath K (V →L[ℝ] W)) t
    f n :
    (product A t f).derivative.jetLp n =
      (product (rightDerivative A) t f.derivative).jetLp n+
        (product (leftDerivative A) t f).jetLp n := by
  exact (jetLp_congr _ _ ((show (product A t f).derivative.field =
   (addField (product (rightDerivative A) t f.derivative)
   (product (leftDerivative A) t f)).field by
      funext x
      apply ext
      intro w
      have hA (D : Space →L[ℝ] V →L[ℝ] W) (v : V) (a : Space) :
          (flipₗᵢ ℝ Space V W).toContinuousLinearEquiv.toContinuousLinearMap D v a = D a v := rfl
      simpa [product, addField_field, derivative,
        leftDerivative, rightDerivative, SmoothCoefficientPath.map_apply,
        SmoothCoefficientPath.derivative, SmoothCoefficientPath.derivativeField_eq,
        hA, flip_apply, compL_apply, add_apply] using (congrArg (fun D => D w) (((A.smooth t).differentiable (by simp) x).hasFDerivAt.clm_apply
            (f.smooth.differentiable (by simp) x).hasFDerivAt).fderiv))) n).trans (jetLp_addField _ _ n)

end EulerLpSmoothCoefficientProduct
