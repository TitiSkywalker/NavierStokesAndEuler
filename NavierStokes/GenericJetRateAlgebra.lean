module

public import NavierStokes.DiagonalResidual
public import Init.Prelude

@[expose] public section

noncomputable section

namespace NavierStokes.GenericDifferentialPolynomial

open Set Filter DiagonalResidual
open scoped Topology ContDiff

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
local instance : NormedAddCommGroup ((D →L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((D →L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance

variable {l : Filter D} {q : D → ℝ} {U : Set D} {f g : D → ℝ}

end NavierStokes.GenericDifferentialPolynomial
