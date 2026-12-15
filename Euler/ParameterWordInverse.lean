module
public import Euler.ParameterWordProduct
public import Euler.BoundedInverseGevrey
public import Euler.OperatorGevreyCalculus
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
# A genuine inverse recurrence for the unchanged word sums

Freeze the actual left inverse at a parameter value. The coefficient
difference vanishes there, so the direct word-product estimate removes the
top unknown term. The same factorial radius is used for input and output.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset EulerJetProductBounds EulerGevrey
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

end EulerParameterWordGevrey
