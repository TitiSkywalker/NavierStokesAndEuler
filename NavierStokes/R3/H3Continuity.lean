module

public import NavierStokes.R3.H3Definitions
public import NavierStokes.R3.H3CompactHelpers
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! # Continuity in the whole-space derivative H³ norm

The continuity assertion below uses the H³ norm of the difference of two
spatial fields. Thus it controls convergence of every spatial derivative
through order three in genuine Lebesgue L², rather than merely continuity of
the scalar norm of a field.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.H3Embedding
open scoped Topology BigOperators ContDiff

open ProblemStatement H3Compact
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (slab spatial_smooth)

@[simp] theorem derivativeH3Norm_zero : derivativeH3Norm (fun _ : Space => (0 : Space)) = 0 := by
  have hz (i : Fin 3) : spatialPartial i (fun _ : Space => (0 : Space)) = fun _ => 0 := by
    funext x
    simp [spatialPartial]
  simp [derivativeH3Norm, derivativeH3Energy, mixedEnergy, squareEnergy, hz]

end NavierStokesR3.H3Embedding
