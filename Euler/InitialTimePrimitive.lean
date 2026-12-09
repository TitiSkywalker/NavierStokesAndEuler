module

public import Euler.TerminalTimePrimitive
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Real

@[expose] public section

/-!
The initial-zero primitive of an actual Bochner L² time field.  In contrast to
the terminal-zero primitive, this applies to the nonzero-terminal paths used
in the activation argument.  The factor `T²/2` is proved from integration.
-/

noncomputable section

namespace EulerInitialTimePrimitive

open MeasureTheory Set EulerTimeLp EulerTerminalTimePrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual real-time primitive, normalized at the initial endpoint. -/
def initialRealPrimitive (T : ℝ) (u : TimeLp T E) (t : ℝ) : E :=
  realPrimitive T u t - realPrimitive T u 0

theorem initialRealPrimitive_eq_integral T (u : TimeLp T E) t :
    initialRealPrimitive T u t = ∫ s in 0..t, zeroExtension T u s :=
  realPrimitive_increment T u 0 t

@[simp] theorem initialRealPrimitive_initial T (u : TimeLp T E) :
    initialRealPrimitive T u 0 = 0 := sub_self _

theorem initialRealPrimitive_continuous T (u : TimeLp T E) :
    Continuous (initialRealPrimitive T u) :=
  (realPrimitive_continuous T u).sub continuous_const

theorem initialRealPrimitive_absolutelyContinuous T (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (initialRealPrimitive T u) 0 T :=
  (realPrimitive_absolutelyContinuous T u).sub
    ((LipschitzWith.const (realPrimitive T u 0)).lipschitzOnWith.absolutelyContinuousOnInterval)

theorem initialRealPrimitive_hasDerivAt_ae [CompleteSpace E] T
    (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (initialRealPrimitive T u) (u t) t := by
  filter_upwards [realPrimitive_hasDerivAt_ae T u] with t ht
  exact ht.sub_const _

/-- The sharp pointwise initial trace estimate. -/
theorem initialRealPrimitive_norm_sq_le T (u : TimeLp T E) t
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖initialRealPrimitive T u t‖ ^ 2 ≤ t * ‖u‖ ^ 2 := by
  rw [initialRealPrimitive_eq_integral]
  simpa [sub_zero] using (norm_integral_sq_le_length_mul (zeroExtension T u) ht.1
      (zeroExtension_integrable T u).intervalIntegrable
      (zeroExtension_norm_sq_integrable T u).intervalIntegrable).trans
    (mul_le_mul_of_nonneg_left (show (∫ s in 0..t, ‖zeroExtension T u s‖ ^ 2) ≤ ‖u‖ ^ 2 by
        rw [intervalIntegral.integral_of_le ht.1]
        exact (setIntegral_le_integral (zeroExtension_norm_sq_integrable T u)
          (Filter.Eventually.of_forall (sq_nonneg ‖zeroExtension T u ·‖))).trans_eq
          (zeroExtension_norm_sq_integral T u)) (by simpa [sub_zero] using ht.1))

def initialPath (T : ℝ) (u : TimeLp T E) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t => initialRealPrimitive T u t,
    (initialRealPrimitive_continuous T u).comp continuous_subtype_val⟩

theorem initialPath_add T (hT : 0 ≤ T) (u v : TimeLp T E) :
    initialPath T (u + v) = initialPath T u + initialPath T v := by
  ext t
  change primitivePath T (u + v) t - primitivePath T (u + v) ⟨0, le_rfl, hT⟩ =
    (primitivePath T u t - primitivePath T u ⟨0, le_rfl, hT⟩) +
      (primitivePath T v t - primitivePath T v ⟨0, le_rfl, hT⟩)
  rw [primitivePath_add]
  simp [ContinuousMap.add_apply]
  abel

theorem initialPath_smul T (hT : 0 ≤ T) (a : ℝ) (u : TimeLp T E) :
    initialPath T (a • u) = a • initialPath T u := by
  ext t
  change primitivePath T (a • u) t - primitivePath T (a • u) ⟨0, le_rfl, hT⟩ =
    a • (primitivePath T u t - primitivePath T u ⟨0, le_rfl, hT⟩)
  rw [primitivePath_smul]
  simp [ContinuousMap.smul_apply, smul_sub]

theorem initialPath_norm_le T (_hT : 0 ≤ T) (u : TimeLp T E) :
    ‖initialPath T u‖ ≤ sqrt T * ‖u‖ := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).2
  intro t
  exact ((fun T u t
      (ht : t ∈ Icc (0 : ℝ) T) ↦ show ‖initialRealPrimitive T u t‖ ≤ sqrt t * ‖u‖ by
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).1
      rw [mul_pow, sq_sqrt ht.1]
      exact initialRealPrimitive_norm_sq_le T u t ht) T u t t.property).trans
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt t.property.2) (norm_nonneg _))

/-- Bounded initial integration of genuine L² data. -/
def initialPrimitive (T : ℝ) (hT : 0 ≤ T) :
    TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ({ toFun := initialPath T
     map_add' := initialPath_add T hT
     map_smul' := fun a u => by
       simpa [RingHom.id_apply] using initialPath_smul T hT a u } :
      TimeLp T E →ₗ[ℝ] C(Icc (0 : ℝ) T, E)).mkContinuous
    (sqrt T) (initialPath_norm_le T hT)

@[simp] theorem initialPrimitive_apply T hT (u : TimeLp T E)
    t :
    initialPrimitive T hT u t = initialRealPrimitive T u t := rfl

@[simp] theorem initialPrimitive_initial T hT (u : TimeLp T E) :
    initialPrimitive T hT u ⟨0, le_rfl, hT⟩ = 0 :=
  initialRealPrimitive_initial T u

theorem initialPrimitive_eq_terminal_sub T hT (u : TimeLp T E)
    t :
    initialPrimitive T hT u t = terminalPrimitive T hT u t - initialTrace T hT u := rfl

def initialPrimitiveTimeLp (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] TimeLp T E :=
  (pathLpOperator T hT).comp (initialPrimitive T hT)

theorem initialPrimitiveTimeLp_ae T hT u :
    (initialPrimitiveTimeLp T hT u : ℝ → E) =ᵐ[timeMeasure T]
      initialRealPrimitive T u := by
  change (pathLp T hT (initialPrimitive T hT u) : ℝ → E) =ᵐ[timeMeasure T] _
  filter_upwards [pathLp_ae T hT (initialPrimitive T hT u),
    ae_restrict_mem measurableSet_Icc] with t ht hA
  rw [ht]
  change initialRealPrimitive T u (projIcc 0 T hT t) = initialRealPrimitive T u t
  rw [projIcc_of_mem hT hA]

theorem initialPrimitiveTimeLp_norm_sq_le T hT (u : TimeLp T E) :
    ‖initialPrimitiveTimeLp T hT u‖ ^ 2 ≤ T ^ 2 / 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  rw [(show (∫ t, ‖(initialPrimitiveTimeLp T hT u : ℝ → E) t‖ ^ 2 ∂timeMeasure T) =
      ∫ t in 0..T, ‖initialRealPrimitive T u t‖ ^ 2 by
      rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae ((initialPrimitiveTimeLp_ae T hT u).mono
        (fun _ h => congrArg (fun v => ‖v‖ ^ 2) h)))]
  exact (show (∫ t in 0..T, ‖initialRealPrimitive T u t‖ ^ 2) ≤ T ^ 2 / 2 * ‖u‖ ^ 2 by
      exact (intervalIntegral.integral_mono_on (μ := volume) hT
          (((initialRealPrimitive_continuous T u).norm.pow 2).intervalIntegrable 0 T)
          ((continuous_id.mul continuous_const).intervalIntegrable (a := 0) (b := T))
          (fun t ht => initialRealPrimitive_norm_sq_le T u t ht)).trans_eq (show (∫ t in 0..T, t * ‖u‖ ^ 2) = T ^ 2 / 2 * ‖u‖ ^ 2 by
          rw [intervalIntegral.integral_mul_const, integral_id]
          norm_num))

end EulerInitialTimePrimitive
