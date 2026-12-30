module
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import NavierStokes.PeriodicIntegration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import NavierStokes.ProblemStatement
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Derivative H³ norms on Euclidean three-space

All integrals in this file use Lebesgue measure on the whole of `ℝ³`.
The positive multiplicities of the eight mixed derivatives agree with the
existing periodic derivative norm and define an equivalent H³ norm.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

def squareEnergy (f : Space → Space) : ℝ := ∫ x, ‖f x‖ ^ 2

def mixedEnergy (f : Space → Space) : ℝ :=
  squareEnergy f +
  squareEnergy (spatialPartial 0 f) +
  squareEnergy (spatialPartial 1 f) +
  squareEnergy (spatialPartial 2 f) +
  squareEnergy (spatialPartial 1 (spatialPartial 0 f)) +
  squareEnergy (spatialPartial 2 (spatialPartial 0 f)) +
  squareEnergy (spatialPartial 2 (spatialPartial 1 f)) +
  squareEnergy (spatialPartial 2 (spatialPartial 1 (spatialPartial 0 f)))

/-- Every ordered coordinate derivative of order at most three is included. -/
def derivativeH3Energy (f : Space → Space) : ℝ :=
  mixedEnergy f +
    (∑ i : Fin 3, ∑ j : Fin 3,
      squareEnergy (spatialPartial i (spatialPartial j f))) +
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      squareEnergy (spatialPartial i (spatialPartial j (spatialPartial k f))))

def derivativeH3Norm (f : Space → Space) : ℝ := Real.sqrt (derivativeH3Energy f)

end NavierStokesR3.H3Embedding
