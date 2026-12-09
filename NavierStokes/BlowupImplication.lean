module

public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Conditional blow-up and obstruction to continuous extension

The terminal inference of Proposition 11.7, independently of the claimed
Navier--Stokes construction. Positive scales approaching zero and a nonzero
limiting profile force divergent velocity norm under a negative real power.
The resulting field cannot be bounded near, or continuously extended to, the
endpoint. No existence theorem for the manuscript's profiles is assumed here.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace NavierStokes.BlowupImplication
open scoped Topology

/-- A positive scale tending to zero has a divergent negative real power. -/
theorem negative_power_tendsto_atTop {ι} {l}
    {q : ι → ℝ} {A : ℝ} (hA : 0 < A)
    (hq : Tendsto q l (𝓝[>] (0 : ℝ))) :
    Tendsto (q · ^ (-A)) l atTop := by
  refine ((tendsto_rpow_atTop hA).comp
      (tendsto_inv_nhdsGT_zero.comp hq)).congr' ?_
  filter_upwards [hq.eventually self_mem_nhdsWithin] with t ht
  change (q t)⁻¹ ^ A = q t ^ (-A)
  rw [Real.inv_rpow (le_of_lt ht), Real.rpow_neg (le_of_lt ht)]

/-- The remaining-time scale `T - t` tends to zero through positive values
as `t` approaches `T` from below. -/
theorem remaining_time_tendsto T :
    Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hA : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [sub_self] using (tendsto_const_nhds : Tendsto (fun _ => T) (𝓝[<] T) (𝓝 T)).sub hA
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (show 0 < T - t from sub_pos.2 ht)

end NavierStokes.BlowupImplication
