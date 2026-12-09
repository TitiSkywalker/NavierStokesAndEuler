module

public import Euler.InitialH1OperatorProduct
public import Euler.TransverseEndpointUniqueness
public import Euler.TransverseFixedSpaceInverse
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
The nonzero-terminal variational inverse on the same fixed coordinate Hilbert
space used by the packet inverse.  The zero-trace correction is an actual
coercive solve.  Full-range frame transport proves exact equality with the
physical endpoint solution, rather than introducing a second unrelated solve.
-/

noncomputable section


namespace EulerTransverseFixedEndpoint

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerCoerciveProjection
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FrameTransport
  EulerTransverseVariationalInverse EulerTransverseFixedSpaceInverse
  EulerTransverseEndpointEnergy

variable {U E V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)
  (hd : ∀ t,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

include hd in
theorem fixedFrameDerivative_trace_zero v :
    initialTrace T hT (fixedFrameDerivative T hT Q Q₁ v) = 0 := by
  change initialTrace T hT (productDerivative T hT Q Q₁ (v : TimeLp T U)) = 0
  rw [initialTrace_productDerivative T hT Q Q₁ hd, (show initialTrace T hT (v : TimeLp T U) = 0 by apply (v.property)), map_zero]

include hd in
/-- The fixed coordinate form is exactly the restriction of the physical initial-zero form. -/
theorem fixedFrame_energy u v :
    ⟪energyOperator T hT H (fixedFrameDerivative T hT Q Q₁ u),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
        ⟪fixedFrameOperator T hT Q Q₁ H u, v⟫_ℝ := by
  simp only [energyOperator_inner, fixedFrameOperator_inner, initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _ (fixedFrameDerivative_trace_zero T hT Q Q₁ hd u), initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _ (fixedFrameDerivative_trace_zero T hT Q Q₁ hd v)]
  rfl

def fixedEndpointCorrection (L : V →L[ℝ] TimeLp T E) :
    V →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
    (fixedCoercivity_pos T hT Q Q₁ c hc)
    (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)).comp
      ((fixedFrameDerivative T hT Q Q₁).adjoint.comp ((energyOperator T hT H).comp L))

def fixedEndpointDerivative (L : V →L[ℝ] TimeLp T E) : V →L[ℝ] TimeLp T E :=
  L - (fixedFrameDerivative T hT Q Q₁).comp
    (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L)

theorem fixedEndpointCorrection_equation L (Y : V)
    v :
    ⟪energyOperator T hT H (fixedFrameDerivative T hT Q Q₁
        (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y)),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
        ⟪energyOperator T hT H (L Y), fixedFrameDerivative T hT Q Q₁ v⟫_ℝ := by
  rw [fixedFrame_energy T hT Q Q₁ H hd]
  change ⟪fixedFrameOperator T hT Q Q₁ H
    (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
      (fixedCoercivity_pos T hT Q Q₁ c hc)
      (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)
      ((fixedFrameDerivative T hT Q Q₁).adjoint (energyOperator T hT H (L Y)))), v⟫_ℝ = _
  simp only [operator_inverse_apply, adjoint_inner_left]

theorem fixedEndpointDerivative_orthogonal L (Y : V)
    v :
    ⟪energyOperator T hT H (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ = 0 := by
  change ⟪energyOperator T hT H (L Y - fixedFrameDerivative T hT Q Q₁
    (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y)), _⟫_ℝ = 0
  simp only [map_sub, inner_sub_left, fixedEndpointCorrection_equation, sub_self]

variable (m : Icc (0 : ℝ) T → E) (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
  (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x, Q t x = η)

include hm in
theorem fixedEndpointDerivative_sub_mem L (Y : V) :
    fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y - L Y ∈
      transverseDerivatives T hT m := by
  let r := fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y
  rw [(show fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y - L Y =
      -(fixedFrameDerivative T hT Q Q₁ r) by
      change (L Y - fixedFrameDerivative T hT Q Q₁ r) - L Y = _
      abel)]
  exact (transverseDerivatives T hT m).neg_mem ((transverseForward T hT Q Q₁ hd m hm r).property : fixedFrameDerivative T hT Q Q₁ r ∈ transverseDerivatives T hT m)

include hm hRange in
theorem fixedEndpointDerivative_physical_orthogonal L (Y : V)
    (v : transverseDerivatives T hT m) :
    ⟪energyOperator T hT H (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y),
      (v : TimeLp T E)⟫_ℝ = 0 := by
  have hv := congrArg (fun z : transverseDerivatives T hT m => (z : TimeLp T E))
    (transverseForward_backward T hT Q Q₁ c hc hQ hd m hm hRange v)
  change fixedFrameDerivative T hT Q Q₁ (transverseBackward T hT Q Q₁ c hc hQ hd m v) =
    (v : TimeLp T E) at hv
  rw [← hv]
  exact fixedEndpointDerivative_orthogonal T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y _

include hm hRange in
/-- The fixed-space solve is the same nonzero-terminal inverse used by activation. -/
theorem fixedEndpointDerivative_eq_endpoint (L : V →L[ℝ] TimeLp T E) :
    fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L =
      endpointDerivative T hT m H K hK hH hsmall L := by
  apply ContinuousLinearMap.ext
  intro Y
  let u := fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y
  let w := endpointDerivative T hT m H K hK hH hsmall L Y
  let d : transverseDerivatives T hT m := ⟨u - w, (show u - w ∈ transverseDerivatives T hT m by
      exact (show (u - L Y) - (w - L Y) = u - w by abel) ▸ ((transverseDerivatives T hT m).sub_mem (fixedEndpointDerivative_sub_mem T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm L Y) (endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y)))⟩
  have hc' := energyOperator_coercive T hT H K hK hH hsmall (u - w)
  rw [(show ⟪energyOperator T hT H (u - w), u - w⟫_ℝ = 0 by
      change ⟪energyOperator T hT H (u - w), (d : TimeLp T E)⟫_ℝ = 0
      rw [map_sub, inner_sub_left, (fixedEndpointDerivative_physical_orthogonal T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange L Y d : ⟪energyOperator T hT H u, (d : TimeLp T E)⟫_ℝ = 0), (show ⟪energyOperator T hT H w, (d : TimeLp T E)⟫_ℝ = 0 by
          rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
          exact endpointDerivative_weak T hT m H K hK hH hsmall L Y d), sub_zero])] at hc'
  exact sub_eq_zero.1 (norm_eq_zero.1 (show ‖u - w‖ = 0 by nlinarith only [hc', norm_nonneg (u - w)]))

end EulerTransverseFixedEndpoint
