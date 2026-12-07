module

public import NavierStokes.SpacetimeEndpoint
public import NavierStokes.DiagonalResidual
public import NavierStokes.LocalScaleGeometry
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Uniform small-scale bounds at bounded similarity radius

The physical similarity scale controls distance to the singular point whenever
`X = radialEnergy / q` remains bounded. Consequently a jet estimate in the
ordinary punctured spacetime neighborhood gives a bound uniform over every
fixed finite range of `X`, for all sufficiently small positive scales.
-/

noncomputable section

namespace NavierStokes.LocalScaleApproach

open Set Filter ProblemStatement
open scoped Topology

/-- An explicit majorant for spacetime distance in the similarity region. -/
def approachMajorant (h X q : ℝ) : ℝ :=
  q + Real.sqrt (2 * X * q + q ^ (1 - 2 * h))

@[simp] theorem approachMajorant_zero {h : ℝ} (hh1 : h < 1 / 2) (X : ℝ) :
    approachMajorant h X 0 = 0 := by
  have hexp : 1 - 2 * h ≠ 0 := by linarith
  simp [approachMajorant, Real.zero_rpow hexp]

end NavierStokes.LocalScaleApproach
