module
public import NavierStokes.WithinPathFamily
public import NavierStokes.JointODE
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Joint ODE jets on closed parameter and pulse domains -/

noncomputable section

namespace NavierStokes.WithinJointODE

open Set Filter Function
open scoped Topology ContDiff

universe u

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

end NavierStokes.WithinJointODE

namespace NavierStokes.WithinJetClosure

open Set Filter
open scoped Topology ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

end NavierStokes.WithinJetClosure
