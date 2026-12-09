module

public import Euler.TimeH1PointwiseBounds
public import Euler.TimeWeakDerivative
public import Euler.TimeLpCoefficientGevrey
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
open Real

@[expose] public section

/-!
# A bounded reconstruction of genuine time-H¹ fields

The pair of L² fields `(p,q)` determines a continuous path by
`mean(p) - mean(Jq) + Jq`. For an actual absolutely continuous representative
of `p` with derivative `q`, this is that representative. Thus parameter
derivatives and all-order bounds pass through one fixed bounded linear map.
-/

noncomputable section

open scoped ContDiff

namespace EulerTimeH1Reconstruction
open scoped ContDiff

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerTimeWeakDerivative EulerTimeH1PointwiseBounds EulerTimeLpCoefficientGevrey
  EulerOperatorGevreyCalculus EulerGevrey

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual time average, expressed using the terminal primitive's initial trace. -/
def mean (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] E :=
  (-T)⁻¹ • initialTrace T hT

/-- The constant part of the reconstruction. -/
def valuePart (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (const ℝ (Icc (0 : ℝ) T)).comp (mean T hT)

/-- The mean-zero primitive part of the reconstruction. -/
def derivativePart (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  terminalPrimitive T hT - (valuePart T hT).comp (primitiveTimeLp T hT)

/-- One fixed bounded linear map from the value/derivative pair to its continuous representative. -/
def reconstruction (T : ℝ) (hT : 0 ≤ T) :
    (TimeLp T E × TimeLp T E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (valuePart T hT).comp (fst ℝ (TimeLp T E) (TimeLp T E)) +
    (derivativePart T hT).comp (snd ℝ (TimeLp T E) (TimeLp T E))

omit [CompleteSpace E] in
/-- The reconstruction is the literal average plus mean-zero terminal primitive. -/
theorem reconstruction_apply T hT (p q : TimeLp T E)
    t :
    reconstruction T hT (p,q) t =
      mean T hT p + (terminalPrimitive T hT q t - mean T hT (primitiveTimeLp T hT q)) := rfl

omit [CompleteSpace E] in
/-- The mean has the expected inverse-square-root time bound. -/
theorem mean_norm_le T hT (p : TimeLp T E) :
    ‖mean T hT p‖ ≤ (T⁻¹ * sqrt T) * ‖p‖ := by
  change ‖(-T)⁻¹ • initialTrace T hT p‖ ≤ _
  rw [norm_smul, norm_inv, norm_neg, norm_of_nonneg hT]
  exact (mul_le_mul_of_nonneg_left (((initialTrace (E := E) T hT).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right (initialTrace_norm_le (E := E) T hT) (norm_nonneg p)) : ‖initialTrace T hT p‖ ≤ sqrt T * ‖p‖) (inv_nonneg.2 hT)).trans_eq (mul_assoc _ _ _).symm

omit [CompleteSpace E] in
/-- Uniform time evaluation is controlled by the actual L² value and derivative. -/
theorem reconstruction_norm_le (T : ℝ) (hT : 0 < T) (p q : TimeLp T E) :
    ‖reconstruction T hT.le (p,q)‖ ≤
      (T⁻¹ * sqrt T) * ‖p‖ + (2 * sqrt T) * ‖q‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  rw [reconstruction_apply]
  exact (norm_add_le _ _).trans ((add_le_add (mean_norm_le T hT.le p)
    ((norm_sub_le _ _).trans (add_le_add (((terminalPrimitive T hT.le q).norm_coe_le_norm t).trans
        (((terminalPrimitive (E := E) T hT.le).le_opNorm q).trans
          (mul_le_mul_of_nonneg_right (terminalPrimitive_norm_le (E := E) T hT.le) (norm_nonneg q))) : ‖terminalPrimitive T hT.le q t‖ ≤ sqrt T * ‖q‖) (show ‖mean T hT.le (primitiveTimeLp T hT.le q)‖ ≤ sqrt T * ‖q‖ by
        apply (mean_norm_le T hT.le _).trans
        exact (mul_le_mul_of_nonneg_left (((primitiveTimeLp (E := E) T hT.le).le_opNorm q).trans
            (mul_le_mul_of_nonneg_right (primitive_norm_le_time (E := E) T hT.le) (norm_nonneg q)) : ‖primitiveTimeLp T hT.le q‖ ≤ T*‖q‖) (by positivity)).trans_eq (show (T⁻¹ * sqrt T) * (T*‖q‖) = sqrt T * ‖q‖ by field_simp))))).trans_eq (by ring))

omit [CompleteSpace E] in
/-- The constant reconstruction component has the sharp polynomial trace cost. -/
theorem valuePart_norm_le (T : ℝ) (hT : 0 < T) :
    ‖valuePart (E := E) T hT.le‖ ≤ T⁻¹ * sqrt T := by
  apply opNorm_le_bound _ (by positivity)
  intro p
  simpa [reconstruction, comp_apply, add_apply, coe_fst', coe_snd',
    map_zero, add_zero, norm_zero, mul_zero] using (reconstruction_norm_le T hT p 0)

omit [CompleteSpace E] in
/-- The mean-zero primitive reconstruction has only a square-root time cost. -/
theorem derivativePart_norm_le (T : ℝ) (hT : 0 < T) :
    ‖derivativePart (E := E) T hT.le‖ ≤ 2 * sqrt T := by
  apply opNorm_le_bound _ (by positivity)
  intro q
  simpa [reconstruction, comp_apply, add_apply, coe_fst', coe_snd',
    map_zero, zero_add, norm_zero, mul_zero] using (reconstruction_norm_le T hT 0 q)

/-- The reconstructed path equals every genuine AC representative with the specified derivative. -/
theorem reconstruction_eq_path T (hT : 0 < T) (p q : TimeLp T E) η
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hp : (p : ℝ → E) =ᵐ[timeMeasure T] η)
    (hq : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (q t) t)
    t :
    reconstruction T hT.le (p,q) t = η t := by
  rw [reconstruction_apply, (show mean T hT.le p = mean T hT.le (primitiveTimeLp T hT.le q) + η T by
      rw [(show p = primitiveTimeLp T hT.le q + constantField T hT.le (η T) by
          apply Lp.ext
          filter_upwards [hp, primitiveTimeLp_ae T hT.le q,
            constantField_ae T hT.le (η T),
            Lp.coeFn_add (primitiveTimeLp T hT.le q) (constantField T hT.le (η T)),
            ae_restrict_mem measurableSet_Icc] with s hps hJs hcs hs hA
          change p s = (primitiveTimeLp T hT.le q + constantField T hT.le (η T)) s
          rw [hps, hs, Pi.add_apply, hJs, hcs]
          exact eq_primitive_add_terminal T hT.le q η hη hq s hA), map_add, (fun T hT v ↦ show mean T hT.le (constantField T hT.le v) = v by
          change (-T)⁻¹ • initialTrace T hT.le (constantField T hT.le v) = v
          rw [initialTrace_constantField, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hT.ne'), one_smul]) T hT])]
  change mean T hT.le (primitiveTimeLp T hT.le q) + η T +
    (realPrimitive T q t - mean T hT.le (primitiveTimeLp T hT.le q)) = η t
  rw [(eq_primitive_add_terminal T hT.le q η hη hq t t.property)]
  abel

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [CompleteSpace E] in
/-- Smooth parameter dependence passes through the fixed H¹ reconstruction. -/
theorem reconstruction_contDiff T hT
    (p q : P → TimeLp T E) {n} (hp : ContDiff ℝ n p) (hq : ContDiff ℝ n q) :
    ContDiff ℝ n (fun x => reconstruction T hT (p x,q x)) := ((valuePart (E := E) T hT).contDiff.comp hp).add
    ((derivativePart (E := E) T hT).contDiff.comp hq)

end EulerTimeH1Reconstruction
