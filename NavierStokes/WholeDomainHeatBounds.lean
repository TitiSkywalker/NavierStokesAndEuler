module
public import NavierStokes.PhysicalWaveSum
import NavierStokes.CommonCoverSolve
import NavierStokes.PhysicalGraphBounds
import NavierStokes.SimilarityProfile
import NavierStokes.SquaredPartition
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

open ProblemStatement PhysicalWaveSum

private theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl m

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

end NavierStokes.WholeDomainHeatBounds
