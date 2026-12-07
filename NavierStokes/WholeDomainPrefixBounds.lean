module

public import NavierStokes.SharpPhysicalLogBounds
public import NavierStokes.MixedFiniteBackground
public import Init.Prelude

@[expose] public section

noncomputable section

namespace NavierStokes.WholeDomainStageBounds

open Set Function Filter ProblemStatement PhysicalWaveSum SharpGluedStageBounds
open scoped Topology ContDiff BigOperators

section Prefix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {h qbig : ℝ} {F : ℕ → SpaceTime → V} {gain initial positive : ℕ → ℝ}

end Prefix

end NavierStokes.WholeDomainStageBounds
