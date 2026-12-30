module
public import NavierStokes.PowerMomentMatrix
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Exponential moments on separated intervals

The logarithmic-coordinate clause of `outgoing:moment-rank` concerns actual
integrals against positive bumps. The intervals may lie anywhere on the real
line. The proof uses the existing Rolle induction for exponential sums.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NavierStokes.ExponentialMomentMatrix

open PowerMomentMatrix

end NavierStokes.ExponentialMomentMatrix
