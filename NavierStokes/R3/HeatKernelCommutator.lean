module

public import NavierStokes.R3.FourierConvolution
public import NavierStokes.R3.HeatKernelFubini
public import NavierStokes.R3.HeatKernelPairedBound
public import NavierStokes.R3.HeatKernelFourier
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import NavierStokes.R3.HeatKernelCancellation

@[expose] public section

/-!
# The pressure commutator

The Fourier-defined double Riesz operator has the actual heat representation.
We first subtract the two time-integrable heat evolutions, insert the cutoff
difference, and only then use the absolute-integrability theorem to interchange
time and space. The resulting kernel has the proved radial `L^(4/3)` majorant.
-/


noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.Comparison
open scoped ENNReal

open ProblemStatement

theorem real_smul_as_complex_mul (a : ℝ) z :
    a • z = (a : ℂ) * z := by
  rw [Algebra.smul_def]
  rfl

theorem integrable_real_smul {α} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : Integrable f μ) (a : ℝ) :
    Integrable (a • f ·) μ := by simp [real_smul_as_complex_mul, hf.const_mul]

/-- Each positive-time Fourier multiplier is convolution with the actual heat Hessian. -/
theorem heatSecondTest_eq_convolution {s} (hs : 0 < s) i j
    ψ x :
    heatSecondTest s i j ψ x =
      ∫ y, heatKernelSecond s i j (x - y) • ψ y := by
  change FourierTransform.fourierInv (fun ξ =>
    (heatSecondSymbol s i j ξ : ℂ) * FourierTransform.fourier (ψ ·) ξ) x = _
  rw [fourierIntegralInv_mul_fourier (integrable_heatSecondSymbol_space hs i j)
    ψ.integrable x]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [fourierIntegralInv_heatSecondSymbol hs i j (x - y), real_smul_as_complex_mul]

/-- The spatial heat-Hessian convolution is integrable at each positive time. -/
theorem heatSecondTest_convolution_integrable {s} (hs : 0 < s) i j
    (ψ : ComplexTest) x :
    Integrable (fun y => heatKernelSecond s i j (x - y) • ψ y) := by
  apply (integrable_fourierIntegralInv_convolution
    (integrable_heatSecondSymbol_space hs i j) ψ.integrable x).congr
  filter_upwards [] with y
  rw [fourierIntegralInv_heatSecondSymbol hs i j (x - y), real_smul_as_complex_mul]

/-- The paired pressure commutator bound for the actual Fourier-defined Riesz operator. -/
theorem riesz_commutator_pair_bound i j
    {φ g : Space → ℝ} {L R}
    (hR : 0 < R) (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    (hg : Integrable g volume)
    ψ ψh (hψh : ∀ x, ψh x = φ x ^ 2 • ψ x)
    (hψ4 : MemLp (ψ ·) 4 volume) :
    ‖∫ x, g x • (rieszTest i j ψh x - φ x ^ 2 • rieszTest i j ψ x)‖ ≤
      (rieszCommutatorConstant * max (2 * L) 1) * R ^ (-(3 / 4) : ℝ) *
        comparisonLpNorm 1 g * comparisonLpNorm 4 (ψ ·) := by
  rw [(show (fun x => g x •
      (rieszTest i j ψh x - φ x ^ 2 • rieszTest i j ψ x)) =
      (fun x => g x • ∫ y, heatCommutatorKernel i j φ x y • ψ y) by
      funext x
      rw [(fun (i j : Fin 3)
        {φ : Space → ℝ} {L R : ℝ}
        (hR : 0 < R) (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
        (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
        (ψ ψh : ComplexTest) (hψh : ∀ x, ψh x = φ x ^ 2 • ψ x)
        (hψ4 : MemLp (ψ ·) 4 volume) x ↦ show rieszTest i j ψh x - φ x ^ 2 • rieszTest i j ψ x =
          ∫ y, heatCommutatorKernel i j φ x y • ψ y by
          rw [rieszTest_eq_integral_heatSecondTest i j ψh x,
            rieszTest_eq_integral_heatSecondTest i j ψ x, ← integral_smul,
            ← integral_sub (integrableOn_heatSecondTest i j ψh x) (integrable_real_smul (integrableOn_heatSecondTest i j ψ x) (φ x ^ 2))]
          calc
            (∫ s in Ioi 0,
                (heatSecondTest s i j ψh x - φ x ^ 2 • heatSecondTest s i j ψ x)) =
                ∫ s in Ioi 0, ∫ y,
                  (heatKernelSecond s i j (x - y) * cutoffSquareDifference φ x y) • ψ y := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              rw [heatSecondTest_eq_convolution hs i j ψh x,
                heatSecondTest_eq_convolution hs i j ψ x, ← integral_smul,
                ← integral_sub (heatSecondTest_convolution_integrable hs i j ψh x)
                  (integrable_real_smul (heatSecondTest_convolution_integrable hs i j ψ x) (φ x ^ 2))]
              apply integral_congr_ae
              filter_upwards [] with y
              rw [hψh y]
              exact cutoffSquareDifference_smul (heatKernelSecond s i j (x - y)) φ (ψ y) x y
            _ = ∫ y, heatCommutatorKernel i j φ x y • ψ y := cancelledTimeKernel_integral_swap
                (heatKernelSecond_joint_measurable i j) hφm ψ.continuous.measurable
                (fun z hz => heatKernelSecond_integrable_time i j hz)
                heatKernelTimeConstant_pos.le hR
                (fun z hz => heatKernelSecond_integral_abs_le i j hz)
                hφ hLip hψ4 x) i j hR hφm hφ hLip ψ ψh hψh hψ4 x])]
  exact heatKernel_paired_commutator_bound i j hR hφm hφ hLip hg hψ4

end NavierStokesR3.Comparison
