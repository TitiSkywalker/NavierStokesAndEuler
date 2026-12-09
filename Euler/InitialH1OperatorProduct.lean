module

public import Euler.InitialTimePrimitive
public import Euler.TimeWeakDerivative
public import Euler.TimeH1FieldProduct
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
Initial-zero versions of the actual H¹ product and reconstruction lemmas.
These permit nonzero terminal values and hence explicit affine coordinate
lifts in the fixed-space endpoint problem.
-/

noncomputable section

namespace EulerInitialTimePrimitive

open MeasureTheory Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FieldProduct
  EulerTimeWeakDerivative

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem eq_initialRealPrimitive_of_ac_hasDerivAt_ae
    T (hT : 0 ≤ T) u (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (u t) t)
    (hzero : η 0 = 0) t (ht : t ∈ Icc (0 : ℝ) T) :
    η t = initialRealPrimitive T u t := by
  have he := eq_realPrimitive_of_ac_hasDerivAt_ae T hT u (η · - η T)
    (hη.sub ((LipschitzWith.const (η T)).lipschitzOnWith.absolutelyContinuousOnInterval))
    (show ∀ᵐ s ∂timeMeasure T, HasDerivAt (η · - η T) (u s) s by
        filter_upwards [hder] with s hs
        exact hs.sub_const _) (sub_self _)
  change η t = realPrimitive T u t - realPrimitive T u 0
  rw [← he t ht, ← (he 0 ⟨le_rfl, hT⟩), hzero]
  abel

omit [CompleteSpace E] in
theorem initialPrimitiveTimeLp_eq_primitive_of_trace_zero
    T hT (u : TimeLp T E) (hu : initialTrace T hT u = 0) :
    initialPrimitiveTimeLp T hT u = primitiveTimeLp T hT u := by
  have h₀ : realPrimitive T u 0 = 0 := hu
  apply Lp.ext
  filter_upwards [initialPrimitiveTimeLp_ae T hT u, primitiveTimeLp_ae T hT u]
    with t hi ht
  rw [hi, ht, initialRealPrimitive, h₀, sub_zero]

variable (T : ℝ) (hT : 0 ≤ T) (A A₁ : C(Icc (0 : ℝ) T, E →L[ℝ] F))

def initialProductDerivative : TimeLp T E →L[ℝ] TimeLp T F :=
  (timeMultiplier T hT A₁).comp (initialPrimitiveTimeLp T hT) + timeMultiplier T hT A

def initialProductPrimitive (u : TimeLp T E) (t : ℝ) : F :=
  extendPath T hT A t (initialRealPrimitive T u t)

omit [CompleteSpace E] [CompleteSpace F] in
theorem initialProductDerivative_ae u :
    (initialProductDerivative T hT A A₁ u : ℝ → F) =ᵐ[timeMeasure T]
      fun t => extendPath T hT A₁ t (initialRealPrimitive T u t) + extendPath T hT A t (u t) := by
  filter_upwards [fieldProductDerivative_ae T hT A A₁ (initialPrimitiveTimeLp T hT u) u,
    initialPrimitiveTimeLp_ae T hT u] with t hd hu
  change fieldProductDerivative T hT A A₁ (initialPrimitiveTimeLp T hT u) u t = _
  rw [hd, hu]

variable (hd : ∀ t,
  HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)

include hd in
omit [CompleteSpace E] [CompleteSpace F] in
theorem initialProductPrimitive_absolutelyContinuous u :
    AbsolutelyContinuousOnInterval (initialProductPrimitive T hT A u) 0 T :=
  clm_apply_absolutelyContinuous (operatorPath_absolutelyContinuous T hT A A₁ hd)
    (initialRealPrimitive_absolutelyContinuous T u)

include hd in
omit [CompleteSpace F] in
theorem initialProductPrimitive_hasDerivAt_ae u :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (initialProductPrimitive T hT A u) (initialProductDerivative T hT A A₁ u t) t :=
  fieldProduct_hasDerivAt_ae T hT A A₁ hd (initialPrimitiveTimeLp T hT u) u
    (initialRealPrimitive T u) (initialPrimitiveTimeLp_ae T hT u)
    (initialRealPrimitive_hasDerivAt_ae T u)

include hd in
theorem initialPrimitive_initialProductDerivative u t :
    initialPrimitive T hT (initialProductDerivative T hT A A₁ u) t =
      A t (initialPrimitive T hT u t) := by
  simpa [initialProductPrimitive, extendPath, projIcc_of_mem hT t.property,
    initialPrimitive_apply] using (eq_initialRealPrimitive_of_ac_hasDerivAt_ae T hT
        (initialProductDerivative T hT A A₁ u) (initialProductPrimitive T hT A u)
        (initialProductPrimitive_absolutelyContinuous T hT A A₁ hd u)
        (initialProductPrimitive_hasDerivAt_ae T hT A A₁ hd u)
        (by simp [initialProductPrimitive, initialRealPrimitive_initial, map_zero]) t t.property).symm

omit [CompleteSpace E] [CompleteSpace F] in
theorem initialProductDerivative_eq_product_of_trace_zero u
    (hu : initialTrace T hT u = 0) :
    initialProductDerivative T hT A A₁ u = productDerivative T hT A A₁ u := by
  change timeMultiplier T hT A₁ (initialPrimitiveTimeLp T hT u) + timeMultiplier T hT A u = _
  rw [initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT u hu]
  rfl

/-- Constants embedded as a genuine bounded operator into time L². -/
def constantFieldOperator : E →L[ℝ] TimeLp T E :=
  (pathLpOperator T hT).comp (const ℝ (Icc (0 : ℝ) T))

omit [CompleteSpace E] in
theorem constantFieldOperator_ae x :
    (constantFieldOperator T hT x : ℝ → E) =ᵐ[timeMeasure T] fun _ => x :=
  pathLp_ae T hT (ContinuousMap.const (Icc (0 : ℝ) T) x)

theorem initialPrimitive_constantFieldOperator (x : E) t :
    initialPrimitive T hT (constantFieldOperator T hT x) t = (t : ℝ) • x := by
  apply Eq.symm
  apply eq_initialRealPrimitive_of_ac_hasDerivAt_ae T hT (constantFieldOperator T hT x)
    (fun s => s • x) ((toSpanSingleton ℝ x).lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval : AbsolutelyContinuousOnInterval (fun s => s • x) 0 T) _ (zero_smul ℝ x) t t.property
  filter_upwards [constantFieldOperator_ae T hT x] with s hs
  rw [hs]
  simpa [id_eq, one_smul] using (hasDerivAt_id s).smul_const x

end EulerInitialTimePrimitive
