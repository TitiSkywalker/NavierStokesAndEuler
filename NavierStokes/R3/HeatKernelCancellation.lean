module

public import NavierStokes.R3.ComparisonSetup
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FunProp.Elab
public import Mathlib.MeasureTheory.Integral.Prod
open Function

@[expose] public section

/-!
# Cancellation in the heat-kernel commutator

The multiplier is the square of a cutoff valued in `[0, 1]`.  Its difference
is bounded by its Lipschitz variation near the diagonal and by `1` everywhere.
The resulting minimum is the cancellation factor used before interchanging
the heat-time and spatial integrals.
-/


noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace NavierStokesR3.Comparison
open scoped ENNReal NNReal

open ProblemStatement

/-- The cancellation factor for the multiplier `φ²`. -/
def cutoffSquareDifference (φ : Space → ℝ) (x y : Space) : ℝ :=
  φ y ^ 2 - φ x ^ 2

theorem abs_sq_sub_sq_le_two_mul_abs_sub {a b}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a ^ 2 - b ^ 2| ≤ 2 * |a - b| := by
  have hab : |a + b| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg ha.1 hb.1)]
    linarith [ha.2, hb.2]
  calc
    |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |a - b| * 2 := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ = 2 * |a - b| := mul_comm _ _

theorem abs_sq_sub_sq_le_one {a b}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a ^ 2 - b ^ 2| ≤ 1 := by
  rw [abs_le]
  have ha2 : a * a ≤ 1 * 1 := mul_le_mul ha.2 ha.2 ha.1 (by norm_num)
  have hb2 : b * b ≤ 1 * 1 := mul_le_mul hb.2 hb.2 hb.1 (by norm_num)
  constructor <;> linarith [sq_nonneg a, sq_nonneg b]

theorem cutoffSquareDifference_abs_le_one {φ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) x y :
    |cutoffSquareDifference φ x y| ≤ 1 :=
  abs_sq_sub_sq_le_one (hφ y) (hφ x)

/-- A form with a real scale parameter, convenient for scaled bump functions. -/
theorem cutoffSquareDifference_abs_le_scaled_min {φ}
    {L R} (hR : 0 < R)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    x y :
    |cutoffSquareDifference φ x y| ≤
      max (2 * L) 1 * min (‖x - y‖ / R) 1 := by
  have hC : |cutoffSquareDifference φ x y| ≤ 2 * L * (‖x - y‖ / R) := by
    have hxy := hLip y x
    rw [norm_sub_rev] at hxy
    calc
      |cutoffSquareDifference φ x y| ≤ 2 * |φ y - φ x| :=
        abs_sq_sub_sq_le_two_mul_abs_sub (hφ y) (hφ x)
      _ ≤ 2 * ((L / R) * ‖x - y‖) := mul_le_mul_of_nonneg_left hxy (by norm_num)
      _ = 2 * L * (‖x - y‖ / R) := by ring
  have hB := cutoffSquareDifference_abs_le_one hφ x y
  have hA : 0 ≤ ‖x - y‖ / R := div_nonneg (norm_nonneg _) hR.le
  by_cases hx : ‖x - y‖ / R ≤ 1
  · rw [min_eq_left hx]
    exact hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hx)), mul_one]
    exact hB.trans (le_max_right _ _)

@[simp] theorem cutoffSquareDifference_self φ x :
    cutoffSquareDifference φ x x = 0 := sub_self _

/-- The time-integrated kernel with cancellation already inserted. -/
def cancelledTimeKernel (K : ℝ → Space → ℝ) (φ : Space → ℝ)
    (x y : Space) : ℝ :=
  ∫ s in Ioi (0 : ℝ), K s (x - y) * cutoffSquareDifference φ x y

/-- The absolute time integral is used to justify the subsequent Fubini step. -/
def absoluteCancelledTimeKernel (K : ℝ → Space → ℝ) (φ : Space → ℝ)
    (x y : Space) : ℝ :=
  ∫ s in Ioi (0 : ℝ), |K s (x - y) * cutoffSquareDifference φ x y|

theorem cancelledTimeKernel_abs_le K φ
    x y :
    |cancelledTimeKernel K φ x y| ≤ absoluteCancelledTimeKernel K φ x y :=
  abs_integral_le_integral_abs

theorem absoluteCancelledTimeKernel_nonneg K φ
    x y : 0 ≤ absoluteCancelledTimeKernel K φ x y :=
  integral_nonneg fun _ => abs_nonneg _

theorem cancelledTimeKernel_integrable_time {K : ℝ → Space → ℝ}
    (hK : ∀ z ≠ 0, IntegrableOn (K · z) (Ioi (0 : ℝ)) volume)
    φ x y :
    IntegrableOn (K · (x - y) * cutoffSquareDifference φ x y)
      (Ioi (0 : ℝ)) volume := by
  by_cases hxy : x = y
  · aesop
  · exact (hK (x - y) (sub_ne_zero.2 hxy)).mul_const _

theorem absoluteCancelledTimeKernel_le {K}
    {φ} {C L R} (hC : 0 ≤ C) (hR : 0 < R)
    (hK : ∀ z ≠ 0, (∫ s in Ioi (0 : ℝ), |K s z|) ≤ C * ‖z‖ ^ (-3 : ℝ))
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    x y :
    absoluteCancelledTimeKernel K φ x y ≤
      (C * max (2 * L) 1) * (‖x - y‖ ^ (-3 : ℝ) * min (‖x - y‖ / R) 1) := by
  by_cases hxy : x = y
  · simp [absoluteCancelledTimeKernel, hxy, cutoffSquareDifference_self]
  calc
    absoluteCancelledTimeKernel K φ x y =
        (∫ s in Ioi (0 : ℝ), |K s (x - y)|) * |cutoffSquareDifference φ x y| := by
      simp [absoluteCancelledTimeKernel, abs_mul, integral_mul_const]
    _ ≤ (C * ‖x - y‖ ^ (-3 : ℝ)) * |cutoffSquareDifference φ x y| :=
      mul_le_mul_of_nonneg_right (hK _ (sub_ne_zero.2 hxy)) (abs_nonneg _)
    _ ≤ (C * ‖x - y‖ ^ (-3 : ℝ)) *
        (max (2 * L) 1 * min (‖x - y‖ / R) 1) :=
      mul_le_mul_of_nonneg_left
        (cutoffSquareDifference_abs_le_scaled_min hR hφ hLip x y) (by positivity : 0 ≤ C * ‖x - y‖ ^ (-3 : ℝ))
    _ = _ := by ring

theorem cancelledTimeKernel_le {K}
    {φ} {C L R} (hC : 0 ≤ C) (hR : 0 < R)
    (hK : ∀ z ≠ 0, (∫ s in Ioi (0 : ℝ), |K s z|) ≤ C * ‖z‖ ^ (-3 : ℝ))
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    x y :
    |cancelledTimeKernel K φ x y| ≤
      (C * max (2 * L) 1) * (‖x - y‖ ^ (-3 : ℝ) * min (‖x - y‖ / R) 1) :=
  (cancelledTimeKernel_abs_le K φ x y).trans
    (absoluteCancelledTimeKernel_le hC hR hK hφ hLip x y)

theorem cancelledTimeIntegrand_measurable {K}
    {φ} (hK : Measurable (uncurry K))
    (hφ : Measurable φ) :
    Measurable (fun p : (Space × Space) × ℝ =>
      K p.2 (p.1.1 - p.1.2) * cutoffSquareDifference φ p.1.1 p.1.2) := by
  have hA : Measurable (fun p : (Space × Space) × ℝ =>
      cutoffSquareDifference φ p.1.1 p.1.2) := by
    unfold cutoffSquareDifference
    fun_prop
  exact (hK.comp (by fun_prop : Measurable (fun p => (p.2, p.1.1 - p.1.2)))).mul hA

theorem cancelledTimeKernel_measurable {K}
    {φ} (hK : Measurable (uncurry K))
    (hφ : Measurable φ) :
    Measurable (uncurry (cancelledTimeKernel K φ)) := (cancelledTimeIntegrand_measurable hK hφ).stronglyMeasurable.integral_prod_right'.measurable

theorem absoluteCancelledTimeKernel_measurable {K}
    {φ} (hK : Measurable (uncurry K))
    (hφ : Measurable φ) :
    Measurable (uncurry (absoluteCancelledTimeKernel K φ)) := by
  change Measurable (fun z : Space × Space => ∫ s in Ioi (0 : ℝ), |K s (z.1 - z.2) * cutoffSquareDifference φ z.1 z.2|)
  simpa [Real.norm_eq_abs] using
    ((cancelledTimeIntegrand_measurable hK hφ).norm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- The algebraic cancellation is inserted before either variable is integrated. -/
theorem cutoffSquareDifference_smul {E} [AddCommGroup E] [Module ℝ E]
    k φ (r : E) x y :
    k • (φ y ^ 2 • r) - φ x ^ 2 • (k • r) =
      (k * cutoffSquareDifference φ x y) • r := by
  simp [cutoffSquareDifference, mul_sub, sub_smul, smul_smul]
  rw [mul_comm (φ x ^ 2) k]

end NavierStokesR3.Comparison
