module
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import NavierStokes.ProblemStatement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Topology.ContinuousMap.Polynomial
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Uniform small-scale bounds at bounded similarity radius

The physical similarity scale controls distance to the singular point whenever
`X = radialEnergy / q` remains bounded. Consequently a jet estimate in the
ordinary punctured spacetime neighborhood gives a bound uniform over every
fixed finite range of `X`, for all sufficiently small positive scales.
-/

noncomputable section

namespace NavierStokes.LocalScaleApproach

open Set Filter ProblemStatement
open scoped Topology

/-- An explicit majorant for spacetime distance in the similarity region. -/
def approachMajorant (h X q : ℝ) : ℝ :=
  q + Real.sqrt (2 * X * q + q ^ (1 - 2 * h))

@[simp] theorem approachMajorant_zero {h : ℝ} (hh1 : h < 1 / 2) (X : ℝ) :
    approachMajorant h X 0 = 0 := by
  have hexp : 1 - 2 * h ≠ 0 := by linarith
  simp [approachMajorant, Real.zero_rpow hexp]

end NavierStokes.LocalScaleApproach
