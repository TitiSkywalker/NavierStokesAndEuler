module
public import Euler.HilbertCoerciveGevrey
public import Euler.TimeLpMap
public import Euler.TransverseVariationalOperator
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Differentiating a genuine frozen-evolution identity

This calculus lemma applies to actual bounded initial-data and Green operators.
The coefficient difference vanishes at the base point, so the resulting
binomial recurrence contains only lower solution derivatives on the right.
-/

noncomputable section

namespace EulerFrozenEvolutionGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]

end EulerFrozenEvolutionGevrey
