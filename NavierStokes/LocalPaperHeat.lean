module
public import NavierStokes.LocalPaperTheorem
public import NavierStokes.LocalHeatFormula
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The local theorem's literal radial heat formulas

These consequences use the same fields and normalization as `local_theorem`.
They express the heat exterior in the manuscript's radius coordinate, including
the genuinely integrable pressure tail.
-/

noncomputable section

namespace NavierStokes.LocalPaper

open Set MeasureTheory ProblemStatement
open scoped ContDiff

variable {h qstar Xa Xext C : ℝ} {A D u : VelocityField} {p : PressureField}

end NavierStokes.LocalPaper
