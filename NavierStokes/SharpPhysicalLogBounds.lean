module

public import NavierStokes.PhysicalStageBounds
public import Init.Prelude

@[expose] public section

noncomputable section

namespace NavierStokes.SharpGluedStageBounds

open Set Function Filter ProblemStatement PhysicalWaveSum
open scoped Topology ContDiff BigOperators

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {h qbig r s : ℝ} {f g : SpaceTime → V} {m : ℕ}

end Algebra

section Sums

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {h qbig r : ℝ} {m : ℕ}

end Sums

end NavierStokes.SharpGluedStageBounds
