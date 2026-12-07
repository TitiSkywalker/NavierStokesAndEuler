module

public import NavierStokes.R3.H3Comparison
public import NavierStokes.R3.SchwartzCompactApproximation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! Weak derivatives of L² fields and the curl of an arbitrary C¹ pressure
gradient. The pressure itself need not be integrable at infinity. -/

noncomputable section

open Set Filter MeasureTheory LineDeriv
open scoped ContDiff Topology BigOperators SchwartzMap LineDeriv

namespace NavierStokesR3.H3PressureDistribution
open scoped ContDiff Topology BigOperators SchwartzMap LineDeriv

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness (spatial_partial_contDiff)
open H3Comparison

end NavierStokesR3.H3PressureDistribution
