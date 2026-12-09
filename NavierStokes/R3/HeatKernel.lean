module

public import NavierStokes.R3.ComparisonSetup
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Tactic.FieldSimp.Lemmas
open Real

@[expose] public section

/-!
# The three dimensional heat kernel

The definitions in this file are the ordinary Gaussian heat kernel and its
coordinate Hessian.  The latter is proved to agree with the spatial derivatives
used in the comparison argument.
-/


noncomputable section

open scoped ContDiff

namespace NavierStokesR3.Comparison
open scoped ContDiff

open ProblemStatement

/-- The Euclidean heat kernel in three spatial dimensions. -/
def heatKernel (s : ℝ) (z : Space) : ℝ :=
  (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * exp (-(‖z‖ ^ 2) / (4 * s))

/-- The explicit coordinate Hessian of the Euclidean heat kernel. -/
def heatKernelSecond (s : ℝ) (i j : Fin 3) (z : Space) : ℝ :=
  (z i * z j / (4 * s ^ 2) - (if i = j then 1 else 0) / (2 * s)) *
    heatKernel s z

theorem heatKernel_nonneg {s} (hs : 0 ≤ s) z :
    0 ≤ heatKernel s z := by
  unfold heatKernel
  exact mul_nonneg (rpow_nonneg (by positivity) _) (exp_nonneg _)

theorem hasFDerivAt_heatKernel {s} (hs : 0 < s) z :
    HasFDerivAt (heatKernel s)
      ((-(heatKernel s z / (2 * s))) • innerSL ℝ z) z := by
  convert! (show HasFDerivAt (fun x => -(‖x‖ ^ 2) / (4 * s))
      ((4 * s)⁻¹ • (-((2 : ℝ) • innerSL ℝ z))) z by
      simpa [Pi.neg_apply, div_eq_mul_inv, mul_comm, two_smul] using
        (hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg.const_mul ((4 * s)⁻¹)).exp.const_mul ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ))) using 1
  ext y
  simp [_root_.smul_apply, _root_.neg_apply,
    innerSL_apply_apply, smul_eq_mul]
  unfold heatKernel
  field_simp
  ; ring

attribute [local simp] NavierStokes.ProblemStatement.coordinateVector

attribute [local simp] EuclideanSpace.inner_single_right

theorem partial_heatKernel {s} (hs : 0 < s) i z :
    partialD i (heatKernel s) z = -(z i / (2 * s)) * heatKernel s z := by
  unfold partialD NavierStokes.PeriodicIntegration.spatialPartial
  rw [(hasFDerivAt_heatKernel hs z).fderiv]
  simp
  ring

theorem differentiable_heatKernel {s} (hs : 0 < s) :
    Differentiable ℝ (heatKernel s) := fun z =>
  (hasFDerivAt_heatKernel hs z).differentiableAt

/-- The explicit Gaussian Hessian is the actual iterated coordinate derivative. -/
theorem heatKernelSecond_eq_partial {s} (hs : 0 < s)
    i j z :
    heatKernelSecond s i j z = partialD i (partialD j (heatKernel s)) z := by
  rw [(funext (partial_heatKernel hs j) : partialD j (heatKernel s) =
      (fun x => -(x j / (2 * s)) * heatKernel s x))]
  unfold partialD NavierStokes.PeriodicIntegration.spatialPartial
  change heatKernelSecond s i j z = fderiv ℝ ((fun x => -(x j / (2 * s))) * heatKernel s) z (NavierStokes.ProblemStatement.coordinateVector i)
  rw [((show HasFDerivAt (fun x => -(x j / (2 * s)))
      ((-((2 * s)⁻¹)) • innerSL ℝ (NavierStokes.ProblemStatement.coordinateVector j)) z by
      convert! (show HasFDerivAt (fun x => x j)
        (innerSL ℝ (NavierStokes.ProblemStatement.coordinateVector j)) z by
          convert! (innerSL ℝ (NavierStokes.ProblemStatement.coordinateVector j)).hasFDerivAt
            (x := z) using 1
          ext x
          simp [
            EuclideanSpace.inner_single_left]).const_mul (-((2 * s)⁻¹)) using 1
      ext x
      ring).mul (hasFDerivAt_heatKernel hs z)).fderiv]
  by_cases hij : i = j
  · subst i
    simp [heatKernelSecond]
    ; field_simp
    ; ring
  · simp [heatKernelSecond, hij]
    ; field_simp
    ; ring

/-- A radial envelope for every component of the Gaussian Hessian. -/
theorem norm_heatKernelSecond_le {s} (hs : 0 < s)
    i j z :
    ‖heatKernelSecond s i j z‖ ≤
      (‖z‖ ^ 2 / (4 * s ^ 2) + 1 / (2 * s)) * heatKernel s z := by
  have hA : 0 < 4 * s ^ 2 := by positivity
  have hB : 0 < 2 * s := by positivity
  rw [heatKernelSecond, norm_mul, norm_of_nonneg (heatKernel_nonneg hs.le z)]
  exact mul_le_mul_of_nonneg_right (show ‖z i * z j / (4 * s ^ 2) - (if i = j then 1 else 0) / (2 * s)‖ ≤
        ‖z‖ ^ 2 / (4 * s ^ 2) + 1 / (2 * s) by
      calc
        _ ≤ ‖z i * z j / (4 * s ^ 2)‖ +
            ‖(if i = j then (1 : ℝ) else 0) / (2 * s)‖ := norm_sub_le _ _
        _ = ‖z i * z j‖ / (4 * s ^ 2) +
            ‖(if i = j then (1 : ℝ) else 0)‖ / (2 * s) := by
          simp only [norm_div, norm_eq_abs, abs_of_pos hA, abs_of_pos hB]
        _ ≤ _ := add_le_add
          (div_le_div_of_nonneg_right (show ‖z i * z j‖ ≤ ‖z‖ ^ 2 by
              rw [norm_mul, pow_two]
              exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j)
                (norm_nonneg _) (norm_nonneg _)) hA.le)
          (div_le_div_of_nonneg_right (show ‖(if i = j then (1 : ℝ) else 0)‖ ≤ 1 by split_ifs <;> norm_num) hB.le)) (heatKernel_nonneg hs.le z)

end NavierStokesR3.Comparison
