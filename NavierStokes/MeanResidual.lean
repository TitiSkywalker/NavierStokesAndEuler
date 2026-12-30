module
import Mathlib.Analysis.Calculus.ContDiff.Comp
public import NavierStokes.AxisymmetricResidual
import NavierStokes.AxisymmetricFields
import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Topology
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Exact angularly averaged Navier--Stokes balances

The average is a normalized actual interval integral. All coordinate derivatives
are Fréchet derivatives on spacetime, and the Reynolds products include the
entire oscillatory velocity.
-/

namespace NavierStokes.MeanResidual

noncomputable section

open ProblemStatement Set Filter MeasureTheory
open AxisymmetricFields (projection)
open AxisymmetricResidual (pack pack_zero pack_one pack_two)
open scoped ContDiff Topology Interval

abbrev Scalar := SpaceTime → ℝ
abbrev Components := Fin 3 → Scalar

noncomputable def period : ℝ := 2 * Real.pi
noncomputable def angularVector : SpaceTime := (0, coordinateVector 1)
noncomputable def angularShift (q : SpaceTime) (a : ℝ) : SpaceTime := q + a • angularVector
noncomputable def radius (q : SpaceTime) : ℝ := q.2 0

@[simp] theorem angularShift_zero (q : SpaceTime) : angularShift q 0 = q := by
  simp [angularShift]

@[simp] theorem radius_angularShift (q : SpaceTime) (a : ℝ) :
    radius (angularShift q a) = radius q := by
  simp [radius, angularShift, angularVector, coordinateVector]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def direction (v : SpaceTime) (f : SpaceTime → E) (q : SpaceTime) : E :=
  fderiv ℝ f q v

noncomputable def dr (f : SpaceTime → E) := direction (0, coordinateVector 0) f
noncomputable def dtheta (f : SpaceTime → E) := direction angularVector f
noncomputable def dz (f : SpaceTime → E) := direction (0, coordinateVector 2) f

noncomputable def average (f : SpaceTime → E) (q : SpaceTime) : E :=
  period⁻¹ • ∫ a in (0 : ℝ)..period, f (angularShift q a)

theorem direction_smooth (v : SpaceTime) {f : SpaceTime → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (direction v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

@[fun_prop] theorem direction_continuous (v : SpaceTime) {f : SpaceTime → E}
    (hf : ContDiff ℝ ∞ f) : Continuous (direction v f) := (direction_smooth v hf).continuous

@[fun_prop] theorem continuous_angularShift (q : SpaceTime) : Continuous (angularShift q) :=
  continuous_const.add (continuous_id.smul continuous_const)

noncomputable def velocity (w : Components) : VelocityField :=
  fun q => pack (w 0 q) (w 1 q) (w 2 q)

@[simp] theorem velocity_apply (w : Components) (q : SpaceTime) (i : Fin 3) :
    velocity w q i = w i q := by
  fin_cases i <;> simp [velocity]

noncomputable def divergence (w : Components) (q : SpaceTime) : ℝ :=
  dr (w 0) q + w 0 q / radius q + dtheta (w 1) q / radius q + dz (w 2) q

/-- The exact Reynolds product of the full oscillatory fields. -/
noncomputable def covariance (osc : Components) (i j : Fin 3) : Scalar :=
  average (fun q => osc i q * osc j q)

noncomputable def fluxDifference (base mean osc : Components) (i j : Fin 3) : Scalar :=
  fun q => base i q * mean j q + mean i q * base j q +
    mean i q * mean j q + covariance osc i j q

end

end NavierStokes.MeanResidual
