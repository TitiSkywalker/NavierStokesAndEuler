module

public import NavierStokes.R3.HeatKernelCancellation
public import NavierStokes.R3.PairedKernelBound
public import NavierStokes.R3.RadialKernelBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

/-!
# Fubini after insertion of the cutoff difference

The time kernel is multiplied by the cutoff difference before estimating its
absolute integral. The resulting radial majorant belongs to `L^(4/3)`, so
Hölder with the `L^4` test function proves integrability on space times time.
-/


noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.Comparison
open scoped ENNReal

open ProblemStatement

/-- The complex pairing integrand, with cancellation already inserted. -/
def cancelledComplexTimeIntegrand (K : ℝ → Space → ℝ) (φ : Space → ℝ)
    (r : Space → ℂ) (x : Space) (ys : Space × ℝ) : ℂ :=
  (K ys.2 (x - ys.1) * cutoffSquareDifference φ x ys.1) • r ys.1

/-- Cancellation justifies exchanging the heat-time and spatial integrals. -/
theorem cancelledTimeKernel_integral_swap {K}
    {φ} {r : Space → ℂ} {C L R}
    (hKmeas : Measurable (Function.uncurry K)) (hφmeas : Measurable φ)
    (hrmeas : Measurable r)
    (hKint : ∀ z ≠ 0, IntegrableOn (K · z) (Ioi (0 : ℝ)) volume)
    (hC : 0 ≤ C) (hR : 0 < R)
    (hKbound : ∀ z ≠ 0, (∫ s in Ioi (0 : ℝ), |K s z|) ≤ C * ‖z‖ ^ (-3 : ℝ))
    (hφrange : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    (hr : MemLp r 4 volume) x :
    (∫ s in Ioi (0 : ℝ), ∫ y,
      (K s (x - y) * cutoffSquareDifference φ x y) • r y) =
      ∫ y, cancelledTimeKernel K φ x y • r y := by
  calc
    (∫ s in Ioi (0 : ℝ), ∫ y,
        (K s (x - y) * cutoffSquareDifference φ x y) • r y) =
        ∫ y, ∫ s in Ioi (0 : ℝ),
          (K s (x - y) * cutoffSquareDifference φ x y) • r y := (integral_integral_swap
        (f := fun y s =>
          (K s (x - y) * cutoffSquareDifference φ x y) • r y) ((fun {K : ℝ → Space → ℝ}
                {φ : Space → ℝ} {r : Space → ℂ} {C L R : ℝ}
                (hKmeas : Measurable (Function.uncurry K)) (hφmeas : Measurable φ)
                (hrmeas : Measurable r)
                (hKint : ∀ z ≠ 0, IntegrableOn (K · z) (Ioi (0 : ℝ)) volume)
                (hC : 0 ≤ C) (hR : 0 < R)
                (hKbound : ∀ z ≠ 0, (∫ s in Ioi (0 : ℝ), |K s z|) ≤ C * ‖z‖ ^ (-3 : ℝ))
                (hφrange : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
                (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
                (hr : MemLp r 4 volume) x ↦ show Integrable (cancelledComplexTimeIntegrand K φ r x)
                  ((volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioi 0))) by
                have hm : AEStronglyMeasurable
                    (fun y => absoluteCancelledTimeKernel K φ x y) volume :=
                  ((absoluteCancelledTimeKernel_measurable hKmeas hφmeas).comp
                    measurable_prodMk_left).aestronglyMeasurable
                apply (integrable_prod_iff (((fun {K : ℝ → Space → ℝ}
                    {φ : Space → ℝ} {r : Space → ℂ}
                    (hK : Measurable (Function.uncurry K)) (hφ : Measurable φ)
                    (hr : Measurable r) ↦ show Measurable (cancelledComplexTimeIntegrand K φ r x) by
                         exact ((cancelledTimeIntegrand_measurable hK hφ).comp (show Measurable (fun p => ((x, p.1), p.2)) by fun_prop)).smul
                           (hr.comp measurable_fst)) hKmeas hφmeas hrmeas).aestronglyMeasurable : AEStronglyMeasurable (cancelledComplexTimeIntegrand K φ r x)
                    ((volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioi 0))))).2
                constructor
                · refine Filter.Eventually.of_forall fun y => ?_
                  exact (cancelledTimeKernel_integrable_time hKint φ x y).smul_const (r y)
                · simpa only [(fun K φ r (x y : Space) ↦ show (∫ s in Ioi (0 : ℝ), ‖cancelledComplexTimeIntegrand K φ r x (y, s)‖) =
                      absoluteCancelledTimeKernel K φ x y * ‖r y‖ by
                    simp only [cancelledComplexTimeIntegrand, norm_smul, Real.norm_eq_abs,
                      absoluteCancelledTimeKernel, integral_mul_const]), smul_eq_mul] using
                    (PairedKernelBound.dominated_section_integrable_and_integral_norm_le_scaled
                        x hm (radialCommutatorKernel_memLp hR) hr.norm (mul_nonneg hC (zero_le_one.trans (le_max_right _ _)) : 0 ≤ C * max (2 * L) 1) (show ∀ᵐ y ∂volume, ‖absoluteCancelledTimeKernel K φ x y‖ ≤
                        (C * max (2 * L) 1) * radialCommutatorKernel R (x - y) by
                            refine Filter.Eventually.of_forall fun y => ?_
                            rw [Real.norm_eq_abs, abs_of_nonneg (absoluteCancelledTimeKernel_nonneg K φ x y)]
                            exact absoluteCancelledTimeKernel_le hC hR hKbound hφrange hLip x y)).1) hKmeas hφmeas hrmeas
              hKint hC hR hKbound hφrange hLip hr x)).symm
    _ = _ := by simp only [cancelledTimeKernel, integral_smul_const]

end NavierStokesR3.Comparison
