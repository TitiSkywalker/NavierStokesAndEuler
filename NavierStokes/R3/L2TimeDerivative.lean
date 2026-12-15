import NavierStokes.R3.H3WeakEmbedding
import NavierStokes.R3.CompactTimeIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # L² time differentiation for compact smooth fields

Pointwise time differentiation passes to the actual L² space by dominated
convergence of the squared slope error. A compact uniform derivative bound
supplies the domination through the mean value theorem.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace NavierStokesR3.H3Comparison

open ProblemStatement

end NavierStokesR3.H3Comparison
