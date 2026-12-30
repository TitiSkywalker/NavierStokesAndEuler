module
public import NavierStokes.DiagonalResidual
import Mathlib.Data.Nat.Choose.Multinomial
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.GenericDifferentialPolynomial

open Set Filter DiagonalResidual
open scoped Topology ContDiff

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
private local instance : NormedAddCommGroup ((D →L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ ((D →L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance

variable {l : Filter D} {q : D → ℝ} {U : Set D} {f g : D → ℝ}

end NavierStokes.GenericDifferentialPolynomial
