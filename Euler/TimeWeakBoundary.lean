module

public import Euler.TimeWeakDerivative
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Recovering the actual initial trace from a full time weak identity

The terminal primitive and its exact integration-by-parts identity identify
both an absolutely continuous representative and its initial trace.  The
boundary value is a conclusion of testing against all terminal-zero H¹ paths.
-/

noncomputable section

namespace EulerTimeWeakBoundary

open MeasureTheory Set InnerProductSpace EulerTimeLp EulerTerminalTimePrimitive
  EulerTimeWeakDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual AC representative with the boundary value forced by the weak form. -/
def boundaryRepresentative (T : ℝ) (hT : 0 ≤ T) (h : TimeLp T E) (b : E) : ℝ → E :=
  fun t => realPrimitive T h t + (b-initialTrace T hT h)

omit [CompleteSpace E] in
/-- This representative has precisely the initial value appearing in the weak form. -/
@[simp] theorem boundaryRepresentative_initial T hT h (b : E) :
    boundaryRepresentative T hT h b 0 = b := by
  change initialTrace T hT h + (b-initialTrace T hT h) = b
  abel

/-- Existence of a genuine AC representative with the derived initial trace and
prescribed a.e. derivative; this also covers the degenerate zero-length interval. -/
theorem exists_ac_representative_with_initial T hT
    p h b
    (hweak : ∀ v,
      ⟪p, v⟫_ℝ + ⟪h, primitiveTimeLp T hT v⟫_ℝ + ⟪b, initialTrace T hT v⟫_ℝ = 0) :
    ∃ η, AbsolutelyContinuousOnInterval η 0 T ∧ η 0 = b ∧
      (p : ℝ → E) =ᵐ[timeMeasure T] η ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt η (h t) t := by
  exact ⟨boundaryRepresentative T hT h b, ((realPrimitive_absolutelyContinuous T h).add
      ((LipschitzWith.const (b-initialTrace T hT h)).lipschitzOnWith.absolutelyContinuousOnInterval) : AbsolutelyContinuousOnInterval (boundaryRepresentative T hT h b) 0 T),
    boundaryRepresentative_initial T hT h b, (show (p : ℝ → E) =ᵐ[timeMeasure T] boundaryRepresentative T hT h b by
        rw [(show p = primitiveTimeLp T hT h + constantField T hT (b-initialTrace T hT h) by
            apply ext_inner_right ℝ
            intro v
            rw [inner_add_left, constantField_inner, inner_sub_left]
            linarith only [(hweak v), (primitive_inner_identity T hT h v)])]
        filter_upwards [Lp.coeFn_add (primitiveTimeLp T hT h)
            (constantField T hT (b-initialTrace T hT h)),
          primitiveTimeLp_ae T hT h, constantField_ae T hT (b-initialTrace T hT h)]
          with t hA hj hc
        simpa [Pi.add_apply, boundaryRepresentative, hj, hc] using hA),
    (show ∀ᵐ t ∂timeMeasure T, HasDerivAt (boundaryRepresentative T hT h b) (h t) t by
        filter_upwards [realPrimitive_hasDerivAt_ae T h] with t ht
        exact ht.add_const (b-initialTrace T hT h))⟩

end EulerTimeWeakBoundary
