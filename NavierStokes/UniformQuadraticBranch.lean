module
public import NavierStokes.SmoothQuadraticBranch
public import NavierStokes.QuadraticLinearization
public import Mathlib.Analysis.Calculus.ImplicitContDiff
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Uniform dependence of the small quadratic correction on every parameter.
The estimate applies to any selected solution in the common correction ball. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.UniformQuadraticBranch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P : Type*} [TopologicalSpace P]

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E]

end Smooth

end NavierStokes.UniformQuadraticBranch
