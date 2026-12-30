module
public import NavierStokes.SmoothPathFamily
public import Mathlib.Analysis.InnerProductSpace.Calculus
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Smooth parameter families on a convex closed domain

The parameter set need not be open. In particular, all mixed one-sided jets
at a slow-time endpoint pass to the actual continuous-path Banach space.
-/

noncomputable section

namespace NavierStokes.WithinPathFamily

open Set Filter Function Metric Asymptotics
open scoped Topology ContDiff
open SmoothPathFamily

universe u

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ}

end NavierStokes.WithinPathFamily
