module

public import Euler.MeanHarmonicLaplacian
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
open EuclideanSpace

@[expose] public section

/-! The scalar R³ H² estimate used for harmonic interior control. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus EulerSobolev
  EulerSmoothSobolev
open scoped ContDiff ENNReal SchwartzMap LineDeriv

theorem partialDerivative_twice f (hf : ContDiff ℝ ∞ f)
    i x :
    partialDerivative (partialDerivative f i) i x =
      iteratedFDeriv ℝ 2 f x (fun _ => single i 1) := by
  rw [iteratedFDeriv_two_apply]
  change (fderiv ℝ (fderiv ℝ f · (EuclideanSpace.single i 1)) x)
    (single i 1) = _
  rw [fderiv_clm_apply (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt : DifferentiableAt ℝ (fderiv ℝ f) x) (differentiableAt_const _)]
  simp

theorem complex_eLpNorm_toReal (f : Space → ℝ) (hf : AEStronglyMeasurable f volume) :
    (eLpNorm (fun x => (f x : ℂ)) 2 volume).toReal = lpNorm f 2 volume := by
  rw [(eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => by simp) : eLpNorm (fun x => (f x : ℂ)) 2 volume = eLpNorm f 2 volume), toReal_eLpNorm hf]

/-- This is the existing Fourier Sobolev estimate applied to the actual scalar
function and its actual twofold coordinate derivatives, with no embedding
estimate supplied as a hypothesis. -/
theorem scalar_pointwise_le_H2 f (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) x :
    |f x| ≤ embeddingConstant 3 2 (by norm_num) *
      (lpNorm f 2 volume + (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i, lpNorm (partialDerivative (partialDerivative f i) i) 2 volume) := by
  have hcF : HasCompactSupport (Complex.ofRealCLM ∘ f) :=
    hc.comp_left (g := Complex.ofRealCLM) (by simp)
  have hsF : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := Complex.ofRealCLM.contDiff.comp hf
  let F : 𝓢(Space, ℂ) := hcF.toSchwartzMap hsF
  have hF (y : Space) : F y = (f y : ℂ) := rfl
  have hB : ‖F.toLp 2‖ = lpNorm f 2 volume := by
    rw [SchwartzMap.norm_toLp]
    change (eLpNorm (fun y => (f y : ℂ)) 2 volume).toReal = _
    exact complex_eLpNorm_toReal f hf.continuous.aestronglyMeasurable
  have hC (i : Fin 3) (y : Space) :
      pureDerivative 3 2 (single i 1) F y =
        (partialDerivative (partialDerivative f i) i y : ℂ) := by
    rw [pureDerivative, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ f) y
      (fun _ => single i 1) = _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    rw [partialDerivative_twice f hf i y]
    rfl
  have hA (i : Fin 3) :
      ‖(pureDerivative 3 2 (single i 1) F).toLp 2‖ =
        lpNorm (partialDerivative (partialDerivative f i) i) 2 volume := by
    rw [SchwartzMap.norm_toLp]
    have heq : (pureDerivative 3 2 (single i 1) F : Space → ℂ) =
        fun y => (partialDerivative (partialDerivative f i) i y : ℂ) := funext (hC i)
    rw [heq]
    exact complex_eLpNorm_toReal _
      (contDiff_partialDerivative _ (contDiff_partialDerivative f hf i) i).continuous.aestronglyMeasurable
  have h := pointwise_le_L2_second_derivatives F x
  rw [hB, hF] at h
  simp_rw [hA] at h
  simpa [Complex.norm_real, Real.norm_eq_abs] using h

theorem lpNorm_sq_eq_integral_norm_sq {V} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (f : Space → V)
    (hf : MemLp f 2 volume) : (lpNorm f 2 volume) ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← (by rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable] : ‖hf.toLp f‖ = lpNorm f 2 volume), ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem lpNorm_sq_eq_integral_sq (f : Space → ℝ) (hf : MemLp f 2 volume) :
    (lpNorm f 2 volume) ^ 2 = ∫ x, f x ^ 2 := by grind [Real.norm_eq_abs, sq_abs, lpNorm_sq_eq_integral_norm_sq]

end EulerMeanHarmonic
