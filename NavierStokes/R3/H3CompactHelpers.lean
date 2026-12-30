module
import Mathlib.MeasureTheory.Covering.Besicovitch
import NavierStokes.PeriodicUniqueness
import NavierStokes.R3.ProblemStatement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import NavierStokes.PeriodicIntegration
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.H3Compact

open ProblemStatement
open NavierStokes.ProblemStatement (coordinateVector)
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (slab spatial_smooth)

private theorem infinity_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  simpa only [ENat.coe_top_add_one] using (le_rfl : (∞ : WithTop ℕ∞) ≤ ∞)

end NavierStokesR3.H3Compact
