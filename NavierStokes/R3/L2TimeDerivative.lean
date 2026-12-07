module

public import NavierStokes.R3.H3WeakEmbedding
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import NavierStokes.R3.CompactTimeIntegral

@[expose] public section

/-! # L² time differentiation for compact smooth fields

Pointwise time differentiation passes to the actual L² space by dominated
convergence of the squared slope error. A compact uniform derivative bound
supplies the domination through the mean value theorem.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace NavierStokesR3.H3Comparison
open scoped Topology ContDiff InnerProductSpace

open ProblemStatement

end NavierStokesR3.H3Comparison
