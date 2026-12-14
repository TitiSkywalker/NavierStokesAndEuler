module
public import NavierStokes.ParticularWaveBounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Real.Irrational
public import NavierStokes.CurlGeometry
public import NavierStokes.FlatZeroExtension
public import NavierStokes.Flatness
public import NavierStokes.GraphCalculus
public import NavierStokes.HarmonicFields
public import NavierStokes.LocalAxisymmetricResidual
public import NavierStokes.MeanResidual
public import NavierStokes.ParametricFlatFactor
public import NavierStokes.ParametricKernelBounds
public import NavierStokes.ResidualCalculus
public import NavierStokes.ResidualRegularity
public import NavierStokes.ResidualStability
public import NavierStokes.SignedCovariance
public import NavierStokes.SimilarityHomogeneity
public import NavierStokes.UniformCone
public import NavierStokes.WeightedODEJets
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# A single deck shift of the actual particular solve

Only invariance under the specified lattice vector is assumed.  Equality of
the actual anchored coefficient and forcing paths gives equality of the
Volterra solves, and a bijective copy reindexing gives the same symmetry of
the periodized velocity and pressure.
-/

noncomputable section

namespace NavierStokes.SubcoverPeriodicity

open Set Function CommonCoverSolve TorusInverse HarmonicCalculus ParticularWaveBounds
open scoped Topology BigOperators

section LinearSolve

variable {P V E : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

end LinearSolve

section ParticularCopies

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

end ParticularCopies

section PeriodizedCopies

variable {P H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

end PeriodizedCopies

section CommonFields

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

end CommonFields

/-! ## The inherited sublattice, without a unit-lattice assertion -/

section SubcoverFields

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

end SubcoverFields

end NavierStokes.SubcoverPeriodicity
