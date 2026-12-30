module
public import NavierStokes.R3.H3Comparison
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import NavierStokes.R3.CompactEnergy
public import NavierStokes.R3.CompactForceBound
public import NavierStokes.R3.H3Approximation
public import NavierStokes.R3.ScalarEnergyBound
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # L² product limits used in Sobolev energy comparison -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.H3Comparison

open NavierStokes.ProblemStatement

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

end NavierStokesR3.H3Comparison
