module

public import Euler.EulerProof
public import Aesop.Main
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
open ENNReal

@[expose] public section

/-! A genuine ordinary-space cutoff-curl dual estimate. All spatial norms and
integrals in this file use Lebesgue measure on Euclidean three-space. -/

noncomputable section

namespace EulerMeanCutoffCurl

open MeasureTheory EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff ENNReal NNReal

/-- Curl of a vector-valued field, using the existing coordinate curl. -/
def vectorCurl (f : Space → Space) : Space → Space :=
  curl (fun i x => f x i)

/-- The fixed homogeneous Sobolev constant for dimension three and exponent two. -/
def sobolevConstant : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2

/-- A three-vector's Euclidean norm is at most the sum of its component norms. -/
theorem norm_le_sum_coordinates (v : Space) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  calc
    ‖v‖ = ‖∑ i, EuclideanSpace.single i (v i)‖ := by rw [(show (∑ i, EuclideanSpace.single i (v i)) = v by
        ext j
        simp)]
    _ ≤ ∑ i, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ := by simp

/-- The coordinate definition of curl is bounded by six times the full derivative norm. -/
theorem norm_vectorCurl_le f x
    (hf : DifferentiableAt ℝ f x) :
    ‖vectorCurl f x‖ ≤ 6 * ‖fderiv ℝ f x‖ := by
  have hc (i j : Fin 3) :
      ‖partialDerivative (f · i) j x‖ ≤ ‖fderiv ℝ f x‖ := by
    rw [partialDerivative, fderiv_coordinate f x hf]
    exact (PiLp.norm_apply_le _ i).trans (by
      simpa using ((fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)))
  calc
    ‖vectorCurl f x‖ ≤ ∑ i, ‖vectorCurl f x i‖ := norm_le_sum_coordinates _
    _ ≤ ∑ _i, (2 * ‖fderiv ℝ f x‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sub_le _ _).trans (by linarith [hc (i+2) (i+1), hc (i+1) (i+2)])
    _ = 6 * ‖fderiv ℝ f x‖ := by simp; ring

/-- Hölder's inequality for the product of the pointwise norms, in real-valued Lp norms. -/
theorem lpNorm_norm_mul_le {E F} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Space → E} {g : Space → F} {p q r} [HolderTriple p q r]
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    lpNorm (fun x => ‖f x‖ * ‖g x‖) r volume ≤ lpNorm f p volume * lpNorm g q volume := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ * ‖g x‖) volume :=
    hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm
  simpa [toReal_mul, coe_toReal, NNReal.coe_one, one_mul,
    toReal_eLpNorm hm,
    toReal_eLpNorm hf.aestronglyMeasurable, toReal_eLpNorm hg.aestronglyMeasurable] using (toReal_mono (by finiteness [hf.eLpNorm_ne_top, hg.eLpNorm_ne_top]) (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := r)
        hf.aestronglyMeasurable hg.aestronglyMeasurable (fun a b => ‖a‖ * ‖b‖) 1
        (Filter.Eventually.of_forall fun x => by simp)))

/-- Smooth compactly supported vector fields have square-integrable actual curl. -/
theorem vectorCurl_memLp f (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : MemLp (vectorCurl f) 2 volume := (((hf.fderiv_right (m := ∞) (by simp)).continuous : Continuous (fderiv ℝ f)).memLp_of_hasCompactSupport (hfc.fderiv ℝ) : MemLp (fderiv ℝ f) 2 volume).of_le_mul (contDiff_curl _ ((contDiff_piLp 2).1 hf) : ContDiff ℝ ∞ (vectorCurl f)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      norm_vectorCurl_le f x ((hf.differentiable (by simp)).differentiableAt))

/-- The L³ cutoff derivative norm can equivalently be written using its actual gradient. -/
theorem lpNorm_gradient_eq_fderiv (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    lpNorm (gradient ψ) 3 volume = lpNorm (fderiv ℝ ψ) 3 volume := by
  have hd : Continuous (fderiv ℝ ψ) := (hψ.fderiv_right (m := ∞) (by simp)).continuous
  have hg : Continuous (gradient ψ) := (InnerProductSpace.toDual ℝ Space).symm.continuous.comp hd
  simp only [← lpNorm_norm hg.aestronglyMeasurable, ← lpNorm_norm hd.aestronglyMeasurable]
  congr 1
  funext x
  exact (fun ψ x ↦ ((InnerProductSpace.toDual ℝ Space).symm.norm_map _ : ‖gradient ψ x‖ = ‖fderiv ℝ ψ x‖)) ψ x

/-- A dimension-only constant, independent of the cutoff, test field, and support radii. -/
def cutoffCurlConstant : ℝ := 6 * (1 + (sobolevConstant : ℝ))

theorem cutoffCurlConstant_pos : 0 < cutoffCurlConstant := by
  unfold cutoffCurlConstant
  positivity

/-- The source's ordinary-space cutoff-curl bound with the actual gradient L³ norm. -/
theorem cutoff_curl_bound (ψ : Space → ℝ) φ
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    lpNorm (vectorCurl (fun x => ψ x • φ x)) 2 volume ≤
      cutoffCurlConstant * (lpNorm ψ ∞ volume + lpNorm (gradient ψ) 3 volume) *
        lpNorm (fderiv ℝ φ) 2 volume := by
  rw [lpNorm_gradient_eq_fderiv ψ hψ]
  refine ((fun ψ φ
      (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) ↦ show lpNorm (vectorCurl (fun x => ψ x • φ x)) 2 volume ≤
        6 * (lpNorm ψ ∞ volume + (sobolevConstant : ℝ) * lpNorm (fderiv ℝ ψ) 3 volume) *
          lpNorm (fderiv ℝ φ) 2 volume by
      let : HolderTriple 3 6 2 := ⟨by
        apply (toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
        norm_num [toReal_add, toReal_inv]⟩
      have hψm : MemLp ψ ∞ volume := hψ.continuous.memLp_of_hasCompactSupport hψc
      have hφm : MemLp φ 6 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
      have hψd : MemLp (fderiv ℝ ψ) 3 volume :=
        (hψ.fderiv_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport (hψc.fderiv ℝ)
      have hφd : MemLp (fderiv ℝ φ) 2 volume :=
        (hφ.fderiv_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport (hφc.fderiv ℝ)
      let a : Space → ℝ := fun x => ‖ψ x‖ * ‖fderiv ℝ φ x‖
      let b : Space → ℝ := fun x => ‖fderiv ℝ ψ x‖ * ‖φ x‖
      have ha : MemLp a 2 volume := hφd.norm.mul' hψm.norm
      calc
        lpNorm (vectorCurl (fun x => ψ x • φ x)) 2 volume ≤
            lpNorm (fun x => 6 * (a x + b x)) 2 volume :=
          lpNorm_mono_real ((ha.add (hφm.norm.mul' hψd.norm : MemLp b 2 volume)).const_mul 6 : MemLp (fun x => 6 * (a x + b x)) 2 volume) (fun x => (fun ψ φ x
          (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) ↦ show ‖vectorCurl (fun y => ψ y • φ y) x‖ ≤
            6 * (‖ψ x‖ * ‖fderiv ℝ φ x‖ + ‖fderiv ℝ ψ x‖ * ‖φ x‖) by
              refine (norm_vectorCurl_le _ x (hψ.smul hφ)).trans ?_
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [fderiv_smul hψ hφ]
              simpa [norm_smul, ContinuousLinearMap.norm_smulRight_apply] using
                norm_add_le (ψ x • fderiv ℝ φ x) ((fderiv ℝ ψ x).smulRight (φ x))) ψ φ x
            ((hψ.differentiable (by simp)).differentiableAt)
            ((hφ.differentiable (by simp)).differentiableAt))
        _ = 6 * lpNorm (a + b) 2 volume := by
          simpa [Pi.add_apply] using lpNorm_fun_natCast_mul 6 (a + b) 2 volume
        _ ≤ 6 * (lpNorm a 2 volume + lpNorm b 2 volume) :=
          mul_le_mul_of_nonneg_left (lpNorm_add_le ha (by norm_num)) (by norm_num)
        _ ≤ 6 * (lpNorm ψ ∞ volume * lpNorm (fderiv ℝ φ) 2 volume +
            lpNorm (fderiv ℝ ψ) 3 volume * lpNorm φ 6 volume) := mul_le_mul_of_nonneg_left (add_le_add
            (lpNorm_norm_mul_le hψm hφd) (lpNorm_norm_mul_le hψd hφm)) (by norm_num)
        _ ≤ 6 * (lpNorm ψ ∞ volume * lpNorm (fderiv ℝ φ) 2 volume +
            lpNorm (fderiv ℝ ψ) 3 volume *
              ((sobolevConstant : ℝ) * lpNorm (fderiv ℝ φ) 2 volume)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left ((fun f
          hf (hfc : HasCompactSupport f) ↦ show lpNorm f 6 volume ≤ (sobolevConstant : ℝ) * lpNorm (fderiv ℝ f) 2 volume by
                have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
                simpa [toReal_mul, coe_toReal,
                  toReal_eLpNorm hf.continuous.aestronglyMeasurable,
                  toReal_eLpNorm hd.aestronglyMeasurable, sobolevConstant] using (toReal_mono (by finiteness [(hd.memLp_of_hasCompactSupport (hfc.fderiv ℝ) : MemLp (fderiv ℝ f) 2 volume).eLpNorm_ne_top]) (eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Space)
                      (hf.of_le (by simp) : ContDiff ℝ 1 f) hfc (p := 2) (p' := 6)
                      (by norm_num) (by simp [Space]) (by norm_num [Space])))) φ hφ hφc) lpNorm_nonneg)
        _ = 6 * (lpNorm ψ ∞ volume + (sobolevConstant : ℝ) * lpNorm (fderiv ℝ ψ) 3 volume) *
            lpNorm (fderiv ℝ φ) 2 volume := by ring) ψ φ hψ hψc hφ hφc).trans ?_
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  have hb : 0 ≤ lpNorm (fderiv ℝ ψ) 3 volume := lpNorm_nonneg
  unfold cutoffCurlConstant
  linarith [mul_nonneg (NNReal.coe_nonneg _ : 0 ≤ (sobolevConstant : ℝ)) (lpNorm_nonneg : 0 ≤ lpNorm ψ ∞ volume)]

end EulerMeanCutoffCurl
