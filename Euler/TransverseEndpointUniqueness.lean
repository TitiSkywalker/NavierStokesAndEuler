module

public import Euler.TransverseEndpointEnergy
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
Uniqueness and trial independence for the actual nonzero-terminal transverse
inverse.  Equal terminal traces and actual tangency place differences in the
existing zero-endpoint Hilbert space; the proved energy coercivity then
identifies all constructions of the same weak solution.
-/

noncomputable section


namespace EulerTransverseEndpointUniqueness

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTransverseVariationalInverse
  EulerTransverseEndpointEnergy EulerDirichletEndpointReduction

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E)

/-- This is membership in the actual zero-endpoint space, obtained from paths
and traces rather than supplied as a compatibility assumption. -/
theorem sub_mem_transverse_of_terminal u v
    (hu : ∀ t, ⟪m t, initialRealPrimitive T u t⟫_ℝ = 0)
    (hv : ∀ t, ⟪m t, initialRealPrimitive T v t⟫_ℝ = 0)
    (hterminal : initialRealPrimitive T u T = initialRealPrimitive T v T) :
    u - v ∈ transverseDerivatives T hT m := by
  apply derivative_mem_of_ac T hT m (u - v)
    (fun t => initialRealPrimitive T u t - initialRealPrimitive T v t)
    ((initialRealPrimitive_absolutelyContinuous T u).sub
      (initialRealPrimitive_absolutelyContinuous T v))
  · filter_upwards [initialRealPrimitive_hasDerivAt_ae T u,
      initialRealPrimitive_hasDerivAt_ae T v, Lp.coeFn_sub u v] with t hud hvd hA
    rw [hA]
    exact hud.sub hvd
  · simp [initialRealPrimitive_initial, sub_self]
  · exact sub_eq_zero.2 hterminal
  · intro t
    rw [inner_sub_right, hu t, hv t, sub_zero]

variable (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (K : ℝ) (hK : 0 ≤ K)
  (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Any actual weak endpoint solution equals the constructed inverse output. -/
theorem endpointDerivative_unique L (Y : V)
    (hL : ∀ t, ⟪m t, initialRealPrimitive T (L Y) t⟫_ℝ = 0)
    u
    (hu : ∀ t, ⟪m t, initialRealPrimitive T u t⟫_ℝ = 0)
    (hterminal : initialRealPrimitive T u T = initialRealPrimitive T (L Y) T)
    (hweak : ∀ v : transverseDerivatives T hT m,
      ⟪u, (v : TimeLp T E)⟫_ℝ -
        ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT u),
          transversePrimitive T hT m v⟫_ℝ = 0) :
    u = endpointDerivative T hT m H K hK hH hsmall L Y := by
  let w := endpointDerivative T hT m H K hK hH hsmall L Y
  let d : transverseDerivatives T hT m := ⟨u - w, (show u - w ∈ transverseDerivatives T hT m by
      exact (show (u - L Y) - (w - L Y) = u - w by abel) ▸ ((transverseDerivatives T hT m).sub_mem (sub_mem_transverse_of_terminal T hT m u (L Y) hu hL hterminal) (endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y)))⟩
  have hc := energyOperator_coercive T hT H K hK hH hsmall (u - w)
  rw [(show ⟪energyOperator T hT H (u - w), u - w⟫_ℝ = 0 by
      change ⟪energyOperator T hT H (u - w), (d : TimeLp T E)⟫_ℝ = 0
      rw [map_sub, inner_sub_left, (show ⟪energyOperator T hT H u, (d : TimeLp T E)⟫_ℝ = 0 by
          rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
          exact hweak d), (show ⟪energyOperator T hT H w, (d : TimeLp T E)⟫_ℝ = 0 by
          rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
          exact endpointDerivative_weak T hT m H K hK hH hsmall L Y d), sub_zero])] at hc
  exact sub_eq_zero.1 (norm_eq_zero.1 (show ‖u - w‖ = 0 by nlinarith only [hc, norm_nonneg (u - w)]))

variable [CompleteSpace V]

end EulerTransverseEndpointUniqueness
