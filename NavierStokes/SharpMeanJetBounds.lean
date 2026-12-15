module
public import NavierStokes.LocalMeanPhysicalBounds
public import NavierStokes.SharpPhysicalLoss
public import NavierStokes.SharpLogWeights
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section
namespace NavierStokes.SharpMeanJetBounds
open Set Function Filter ProblemStatement PhysicalWaveSum LocalPhysicalCopyBounds
open PhysicalMeanJetBounds LocalMeanPhysicalBounds
open scoped Topology ContDiff BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def meanLoss (h degree : ℝ) (m : ℕ) : ℝ := (m:ℝ)*(1+h)+degree

variable {h degree a b : ℝ} {N Δ : ℕ} {U : Set PhysicalGraphBounds.Plane}

end NavierStokes.SharpMeanJetBounds
