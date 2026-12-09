module

public import Euler.TimeH1WeakPairing
public import Euler.TimeContinuousPrimitive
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
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
Uniqueness for an actual twice differentiable zero-endpoint path follows
from the source short-time energy coercivity. The differential residual
need only be orthogonal to the displacement, as for a constrained frame
equation. No inverse or uniqueness assertion is assumed.
-/

noncomputable section

namespace EulerTimeEndpointEnergyUniqueness

open Set MeasureTheory InnerProductSpace EulerTimeLp EulerVolterraConvolution
  EulerInitialTimePrimitive EulerTerminalTimePrimitive EulerTimeContinuousPrimitive
  EulerTimeH1WeakPairing EulerTransverseEndpointEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem zero_of_energy_equation T hT (hTpos : 0 < T)
    (H : C(Icc (0 : ℝ) T,E →L[ℝ] E)) K (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x,x⟫_ℝ ≤ K*‖x‖^2)
    (hsmall : K*(T^2/2) ≤ 1/2)
    (p u q : C(Icc (0 : ℝ) T,E))
    (hp : ∀ t,
      HasDerivWithinAt (extendPath T hT p) (u t) (Icc (0 : ℝ) T) t)
    (hu : ∀ t,
      HasDerivWithinAt (extendPath T hT u) (q t) (Icc (0 : ℝ) T) t)
    (hzero : p ⟨0,le_rfl,hT⟩ = 0) (hterminal : p ⟨T,hT,le_rfl⟩ = 0)
    (heq : ∀ t, ⟪q t+H t (p t),p t⟫_ℝ = 0) : p = 0 ∧ u = 0 := by
  let pu := pathLp T hT u
  let pp := pathLp T hT p
  let pq := pathLp T hT q
  have hA : ⟪pq+timeMultiplier T hT H pp,pp⟫_ℝ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_add pq (timeMultiplier T hT H pp),
      pathLp_ae T hT p,pathLp_ae T hT q,timeMultiplier_ae T hT H pp]
      with t hC hpt hqt hHt
    change ⟪(pq+timeMultiplier T hT H pp) t,pp t⟫_ℝ = 0
    rw [hC,Pi.add_apply,hHt]
    change ⟪pathLp T hT q t+extendPath T hT H t (pathLp T hT p t),
      pathLp T hT p t⟫_ℝ = 0
    rw [hpt,hqt]
    exact heq (projIcc 0 T hT t)
  have hB := energyOperator_coercive T hT H K hK hH hsmall pu
  rw [(show ⟪energyOperator T hT H pu,pu⟫_ℝ = 0 by
      rw [energyOperator_inner,(show initialPrimitiveTimeLp T hT pu = pp by
          change pathLp T hT (initialPrimitive T hT pu) = pp
          rw [primitive_eq_path T hT p u hp hzero]),(show ⟪pu,pu⟫_ℝ = -⟪pq,pp⟫_ℝ by
          have hh := pathLp_inner_zero_trace T hT u q hu pu (initialTrace_eq_zero T hT p u hp hzero hterminal : initialTrace T hT pu = 0)
          rw [(primitiveTimeLp_eq_pathLp T hT p u hp hzero hterminal : primitiveTimeLp T hT pu = pp)] at hh
          exact hh)]
      rw [inner_add_left] at hA
      linarith only [hA])] at hB
  have hpu : pu = 0 := by
    apply norm_eq_zero.1
    nlinarith only [norm_nonneg pu, hB]
  refine ⟨(show p = 0 by
      rw [← primitive_eq_path T hT p u hp hzero]
      change initialPrimitive T hT pu = 0
      simp only [hpu, map_zero]),?_⟩
  apply pathLp_injective T hT hTpos
  change pu = pathLp T hT 0
  rw [hpu]
  apply ((pathLpOperator T hT).map_zero).symm

end EulerTimeEndpointEnergyUniqueness
