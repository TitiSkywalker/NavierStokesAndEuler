module
public import NavierStokes.R3.H3WeakEmbedding
public import Mathlib.MeasureTheory.Function.L2Space
public import NavierStokes.R3.CompactEnergy
public import NavierStokes.R3.CompactForceBound
public import NavierStokes.R3.H3Approximation
public import NavierStokes.R3.H3Embedding
public import NavierStokes.R3.ScalarEnergyBound
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

open ProblemStatement

end NavierStokesR3.H3Comparison
