module

public import NavierStokes.R3.GaussianMoments
public import NavierStokes.R3.RieszHeatRepresentation
public import NavierStokes.R3.RieszTestOperators
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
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
public import Mathlib.Analysis.Fourier.Inversion
public import NavierStokes.R3.HeatKernel
open FourierTransform

@[expose] public section

/-!
# Fourier representation of the heat kernel

The ordinary Gaussian Fourier formula is normalized to the three dimensional
heat kernel used in the comparison proof. Two justified differentiations of
the inverse Fourier integral identify the Hessian multiplier with its kernel.
-/


noncomputable section

open MeasureTheory

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- Inverse Fourier transform of the heat semigroup's Gaussian multiplier. -/
theorem fourierIntegralInv_heatGaussian {s} (hs : 0 < s) z :
    fourierInv
        (fun ξ : Space => (Real.exp (-(4 * Real.pi ^ 2 * s) * ‖ξ‖ ^ 2) : ℂ)) z =
      (heatKernel s z : ℂ) := by
  have ha : 0 < 4 * Real.pi ^ 2 * s := by positivity
  have hb : 0 < 4 * Real.pi * s := by positivity
  rw [Real.fourierInv_eq_fourier_neg, (fun {a : ℝ} ha z ↦ show FourierTransform.fourier (fun ξ : Space => (Real.exp (-a * ‖ξ‖ ^ 2) : ℂ)) z =
        (((Real.pi / a) ^ (3 / 2 : ℝ) *
          Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 / a) : ℝ) : ℂ) by
      have h := fourier_gaussian_innerProductSpace
        (V := Space) (b := (a : ℂ)) (ha) z
      rw [(show Module.finrank ℝ Space = 3 by simp [Space, NavierStokes.ProblemStatement.Space])] at h
      norm_num only [Nat.cast_ofNat] at h
      rw [(show ((Real.pi : ℂ) / (a : ℂ)) ^ ((3 : ℂ) / 2) =
          (((Real.pi / a) ^ (3 / 2 : ℝ) : ℝ) : ℂ) by
          rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
          simp)] at h
      simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_pow] using h) ha]
  simp only [norm_neg]
  rw [(show (Real.pi / (4 * Real.pi ^ 2 * s)) ^ (3 / 2 : ℝ) =
      (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) by
      rw [(show Real.pi / (4 * Real.pi ^ 2 * s) = (4 * Real.pi * s)⁻¹ by field_simp [Real.pi_ne_zero, hs.ne']), Real.rpow_def_of_pos (inv_pos.2 hb), Real.rpow_def_of_pos hb,
        Real.log_inv]
      congr 1
      ring), (show -Real.pi ^ 2 * ‖z‖ ^ 2 / (4 * Real.pi ^ 2 * s) =
      -(‖z‖ ^ 2) / (4 * s) by field_simp [Real.pi_ne_zero, hs.ne'])]
  rfl

theorem continuous_complex_coordinate i :
    Continuous (fun x : Space => (x i : ℂ)) := Complex.continuous_ofReal.comp
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous)

theorem norm_coordinate_multiplier_le c i
    (f : Space → ℂ) ξ :
    ‖c * (ξ i : ℂ) * f ξ‖ ≤ ‖c‖ * (‖ξ‖ * ‖f ξ‖) := by
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖c‖ * ‖ξ‖ * ‖f ξ‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show ‖(ξ i : ℂ)‖ ≤ ‖ξ‖ by simpa [Complex.norm_real] using PiLp.norm_apply_le ξ i) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem integrable_coordinate_multiplier {f : Space → ℂ}
    c i (hf : AEStronglyMeasurable f)
    (h1 : Integrable (fun ξ => ‖ξ‖ * ‖f ξ‖)) :
    Integrable (fun ξ => c * (ξ i : ℂ) * f ξ) := by
  apply (h1.const_mul ‖c‖).mono'
  · exact (continuous_const.mul (continuous_complex_coordinate i)).aestronglyMeasurable.mul hf
  · filter_upwards with ξ
    exact norm_coordinate_multiplier_le c i f ξ

theorem partialD_ofReal {f : Space → ℝ} (hf : Differentiable ℝ f)
    i z :
    partialD i (fun x => (f x : ℂ)) z = (partialD (E := ℝ) i f z : ℂ) := by
  unfold partialD NavierStokes.PeriodicIntegration.spatialPartial
  change fderiv ℝ (Complex.ofRealCLM ∘ f) z
    (NavierStokes.ProblemStatement.coordinateVector i) = _
  simp only [((Complex.ofRealCLM.hasFDerivAt).comp z (hf z).hasFDerivAt).fderiv]
  rfl

attribute [local simp] NavierStokes.ProblemStatement.coordinateVector

theorem differentiable_partial_heatKernel {s} (hs : 0 < s) j :
    Differentiable ℝ (partialD j (heatKernel s)) := by
  rw [show partialD j (heatKernel s) =
    (fun x => -(x j / (2 * s)) * heatKernel s x) from
    funext (partial_heatKernel hs j)]
  simpa only [div_eq_mul_inv] using!
    (((show Differentiable ℝ (fun x => x j) by
        convert! (innerSL ℝ (NavierStokes.ProblemStatement.coordinateVector j)).differentiable
          using 1
        ext x
        simp [EuclideanSpace.inner_single_left]).mul_const ((2 * s)⁻¹)).neg.mul (differentiable_heatKernel hs))

theorem heatKernelFourierData {s} (hs : 0 < s) i j :
    Integrable (fun ξ => (heatSecondSymbol s i j ξ : ℂ)) ∧
      ∀ z, fourierInv
        (fun ξ => (heatSecondSymbol s i j ξ : ℂ)) z =
          (heatKernelSecond s i j z : ℂ) := by
  let a : ℝ := 4 * Real.pi ^ 2 * s
  let g : Space → ℂ := fun ξ => (Real.exp (-a * ‖ξ‖ ^ 2) : ℂ)
  let c : ℂ := 2 * Real.pi * Complex.I
  let f1 : Space → ℂ := fun ξ => c * (ξ j : ℂ) * g ξ
  let f2 : Space → ℂ := fun ξ => c * (ξ i : ℂ) * f1 ξ
  have ha : 0 < a := by dsimp [a]; positivity
  have hg : Integrable g := integrable_complex_gaussian ha
  have hg1 : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) := by
    simpa only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      integrable_norm_gaussian ha
  have hf1 : Integrable f1 :=
    integrable_coordinate_multiplier c j hg.aestronglyMeasurable hg1
  have hA : Integrable (fun ξ => ‖ξ‖ * ‖f1 ξ‖) :=
    (fun {f : Space → ℂ}
      c i (hf : AEStronglyMeasurable f)
      (h2 : Integrable (fun ξ : Space => ‖ξ‖ ^ 2 * ‖f ξ‖)) ↦ show Integrable (fun ξ => ‖ξ‖ * ‖c * (ξ i : ℂ) * f ξ‖) by
        apply (h2.const_mul ‖c‖).mono'
        · exact continuous_norm.aestronglyMeasurable.mul ((continuous_const.mul (continuous_complex_coordinate i)).aestronglyMeasurable.mul hf : AEStronglyMeasurable (fun ξ => c * (ξ i : ℂ) * f ξ)).norm
        · filter_upwards with ξ
          rw [norm_mul, norm_norm, norm_norm]
          calc
            _ ≤ ‖ξ‖ * (‖c‖ * (‖ξ‖ * ‖f ξ‖)) :=
              mul_le_mul_of_nonneg_left (norm_coordinate_multiplier_le c i f ξ) (norm_nonneg _)
            _ = _ := by ring) c j hg.aestronglyMeasurable (show Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖) by
        simpa only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
          integrable_norm_sq_gaussian ha)
  have hB : f2 = (fun ξ => (heatSecondSymbol s i j ξ : ℂ)) := by
    funext ξ
    dsimp [f2, f1, g, c, a]
    unfold heatSecondSymbol
    rw [(show -(4 * Real.pi ^ 2 * s) * ‖ξ‖ ^ 2 =
        -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s by ring)]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  constructor
  · rw [← hB]
    apply (integrable_coordinate_multiplier c i hf1.aestronglyMeasurable hA : Integrable f2)
  · intro z
    rw [← hB, ← (show partialD i (fourierInv f1) = fourierInv f2 by
        funext x
        unfold partialD NavierStokes.PeriodicIntegration.spatialPartial
        simpa [c,
          EuclideanSpace.inner_single_right] using
          RieszTestOperators.fderiv_fourierInv_apply hf1 hA x
            (NavierStokes.ProblemStatement.coordinateVector i)), ← (show partialD j (fourierInv g) = fourierInv f1 by
        funext x
        unfold partialD NavierStokes.PeriodicIntegration.spatialPartial
        simpa [c,
          EuclideanSpace.inner_single_right] using
          RieszTestOperators.fderiv_fourierInv_apply hg hg1 x
            (NavierStokes.ProblemStatement.coordinateVector j)), (show fourierInv g = (fun x => (heatKernel s x : ℂ)) by
        funext x
        exact fourierIntegralInv_heatGaussian hs x)]
    exact (fun {s : ℝ} hs
      (i j : Fin 3) z ↦ show partialD i (partialD j (fun x => (heatKernel s x : ℂ))) z =
        (heatKernelSecond s i j z : ℂ) by
        rw [(funext (partialD_ofReal (differentiable_heatKernel hs) j) : partialD j (fun x => (heatKernel s x : ℂ)) =
            (fun x => (partialD (E := ℝ) j (heatKernel s) x : ℂ))), partialD_ofReal (differentiable_partial_heatKernel hs j) i z,
          ← heatKernelSecond_eq_partial hs i j z]) hs i j z

/-- The positive-time heat Hessian multiplier is integrable in frequency. -/
theorem integrable_heatSecondSymbol_space {s} (hs : 0 < s) i j :
    Integrable (fun ξ => (heatSecondSymbol s i j ξ : ℂ)) :=
  (heatKernelFourierData hs i j).1

/-- The inverse Fourier transform of the heat Hessian multiplier is its actual kernel. -/
theorem fourierIntegralInv_heatSecondSymbol {s} (hs : 0 < s)
    i j z :
    fourierInv (fun ξ => (heatSecondSymbol s i j ξ : ℂ)) z =
      (heatKernelSecond s i j z : ℂ) :=
  (heatKernelFourierData hs i j).2 z

end NavierStokesR3.Comparison
