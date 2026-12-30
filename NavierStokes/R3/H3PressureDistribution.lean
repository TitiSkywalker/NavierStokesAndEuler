module
public import NavierStokes.R3.H3Comparison
public import NavierStokes.R3.SchwartzCompactApproximation
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import NavierStokes.R3.CompactEnergy
public import NavierStokes.R3.CompactForceBound
public import NavierStokes.R3.ComparisonSetup
public import NavierStokes.R3.H3Approximation
public import NavierStokes.R3.ScalarEnergyBound
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Weak derivatives of L² fields and the curl of an arbitrary C¹ pressure
gradient. The pressure itself need not be integrable at infinity. -/

noncomputable section

open Set Filter MeasureTheory LineDeriv
open scoped ContDiff Topology BigOperators SchwartzMap LineDeriv

namespace NavierStokesR3.H3PressureDistribution

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (spatial_partial_contDiff)
open H3Comparison

end NavierStokesR3.H3PressureDistribution
