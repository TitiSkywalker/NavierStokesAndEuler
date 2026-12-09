module

public import Euler.TransverseInitialCoordinates
public import Euler.TransverseEndpointBounds
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics
public import Euler.TransverseStrongEstimates

@[expose] public section

/-!
The actual left inverse of initial-zero moving-frame differentiation.  This
gives polynomial coordinate estimates for nonzero-terminal paths, including
differences between frames, without estimating a forward evolution.
-/

noncomputable section


namespace EulerTransverseInitialInverse

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FrameTransport
  EulerTransverseGramInverse EulerTransverseGramPath EulerTransverseInitialCoordinates
  EulerTransverseStrongEstimates EulerTransverseEndpointBounds

open scoped Topology

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)
  (hd : ∀ t,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

def initialCoordinateOperator : TimeLp T E →L[ℝ] TimeLp T U :=
  initialProductDerivative T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)

include hd in
theorem initialCoordinates_product u (t : Icc (0 : ℝ) T) :
    initialCoordinates T hT Q c hc hQ (initialProductDerivative T hT Q Q₁ u) t =
      initialRealPrimitive T u t := by
  have he := initialPrimitive_initialProductDerivative T hT Q Q₁ hd u t
  change initialRealPrimitive T (initialProductDerivative T hT Q Q₁ u) t =
    Q t (initialRealPrimitive T u t) at he
  simp [initialCoordinates, extendPath, projIcc_of_mem hT t.property, he]
  exact frameLeftInverse_apply (Q t) c hc (hQ t) _

include hd in
/-- Differentiating the true initial primitive proves the left-inverse identity. -/
theorem initialCoordinateOperator_product u :
    initialCoordinateOperator T hT Q Q₁ c hc hQ (initialProductDerivative T hT Q Q₁ u) = u := by
  apply Lp.ext
  filter_upwards [(show ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T by
      change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo),
    (initialCoordinates_h1 T hT Q Q₁ c hc hQ hd (initialProductDerivative T hT Q Q₁ u)).2.2,
    initialRealPrimitive_hasDerivAt_ae T u] with t ht hA hu
  exact hA.unique (hu.congr_of_eventuallyEq (show initialCoordinates T hT Q c hc hQ (initialProductDerivative T hT Q Q₁ u) =ᶠ[𝓝 t]
      initialRealPrimitive T u by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact initialCoordinates_product T hT Q Q₁ c hc hQ hd u ⟨s, hs⟩))

theorem initialCoordinateOperator_norm_le :
    ‖initialCoordinateOperator T hT Q Q₁ c hc hQ‖ ≤ transportCost T Q Q₁ c := by
  have hb := product_norm_le T hT (initialPrimitiveTimeLp T hT)
    (initialPrimitive_norm_le_time T hT) (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
  change ‖initialCoordinateOperator T hT Q Q₁ c hc hQ‖ ≤ _ at hb
  apply hb.trans ((add_le_add
      (mul_le_mul_of_nonneg_left (frameLeftInverseDerivativePath_norm T Q Q₁ c hc hQ) hT)
      (frameLeftInversePath_norm T Q c hc hQ)).trans _)
  unfold transportCost
  linarith

include hd hc hQ in
theorem norm_le_initialProductDerivative u :
    ‖u‖ ≤ transportCost T Q Q₁ c * ‖initialProductDerivative T hT Q Q₁ u‖ := by
  calc
    ‖u‖ = ‖initialCoordinateOperator T hT Q Q₁ c hc hQ (initialProductDerivative T hT Q Q₁ u)‖ := by
      rw [initialCoordinateOperator_product T hT Q Q₁ c hc hQ hd]
    _ ≤ ‖initialCoordinateOperator T hT Q Q₁ c hc hQ‖ *
        ‖initialProductDerivative T hT Q Q₁ u‖ := le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (initialCoordinateOperator_norm_le T hT Q Q₁ c hc hQ)
      (norm_nonneg _)

include hd hc hQ in
/-- A difference of coordinate derivatives is bounded by the physical
difference and the literal change of the frame coefficients. -/
theorem norm_sub_le_initialProductDerivative
    (P P₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) u v :
    ‖u-v‖ ≤ transportCost T Q Q₁ c *
      (‖initialProductDerivative T hT Q Q₁ u - initialProductDerivative T hT P P₁ v‖ +
        (T * ‖Q₁-P₁‖ + ‖Q-P‖) * ‖v‖) := by
  apply (norm_le_initialProductDerivative T hT Q Q₁ c hc hQ hd (u-v)).trans
  apply mul_le_mul_of_nonneg_left _ (transportCost_pos T hT Q Q₁ c hc).le
  rw [(show initialProductDerivative T hT Q Q₁ (u-v) =
      (initialProductDerivative T hT Q Q₁ u - initialProductDerivative T hT P P₁ v) -
        (initialProductDerivative T hT Q Q₁ - initialProductDerivative T hT P P₁) v by
      simp only [map_sub, sub_apply]
      abel)]
  apply (norm_sub_le _ _).trans (add_le_add (le_refl _) _)
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (product_sub_norm_le T hT _ (initialPrimitive_norm_le_time T hT) Q Q₁ P P₁) (norm_nonneg v))

end EulerTransverseInitialInverse
