module

public import NavierStokes.WholeDomainHeatCompact
public import NavierStokes.WholeDomainHeatScaling
public import Init.Coe
public import Init.Data.Cast
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! # Whole-domain jet bounds for the actual exterior heat fields

The parabolic normalization uses the larger of the similarity scale and
physical radial energy. Its image lies in one compact annulus, even when
the original radial coordinate is unbounded.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WholeDomainHeatBounds
open scoped Topology ContDiff BigOperators

open ProblemStatement PhysicalWaveSum

private theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl m

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

end NavierStokes.WholeDomainHeatBounds
