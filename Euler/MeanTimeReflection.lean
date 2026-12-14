module
public import Euler.MeanSolenoidalReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Homotopy.Basic
public import Euler.TimeLpBoundedMap
import Euler.TerminalTimePrimitive
import Euler.TimeH1Reconstruction
import Euler.TimeH1PointwiseBounds
import Euler.TimeLpCoefficientGevrey
import Euler.TimeWeakDerivative
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Genuine spatial reflection on the mean time Hilbert spaces. -/

noncomputable section

namespace EulerMeanTimeReflection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  EulerTimeLp EulerTerminalTimePrimitive EulerTimeLpBoundedMap EulerTimeH1Reconstruction

/-- Reflection restricted to the actual ordinary solenoidal subspace. -/
def solenoidalReflection : solenoidalSpace →ₗᵢ[ℝ] solenoidalSpace where
  toLinearMap := (reflection.toLinearMap.comp solenoidalSpace.subtype).codRestrict
    solenoidalSpace (fun u => reflection_solenoidal_mem u.property)
  norm_map' := fun u => reflection.norm_map (u : L2)

@[simp] theorem solenoidalReflection_coe (u : solenoidalSpace) :
    (solenoidalReflection u : L2) = reflection (u : L2) := rfl

@[simp] theorem solenoidalReflection_involutive (u : solenoidalSpace) :
    solenoidalReflection (solenoidalReflection u) = u :=
  Subtype.ext (reflection_involutive (u : L2))

def timeReflection (T : ℝ) : TimeLp T L2 →ₗᵢ[ℝ] TimeLp T L2 :=
  timeLiftIsometry T reflection

def timeSolenoidalReflection (T : ℝ) :
    TimeLp T solenoidalSpace →ₗᵢ[ℝ] TimeLp T solenoidalSpace :=
  timeLiftIsometry T solenoidalReflection

theorem timeReflection_ae (T : ℝ) (u : TimeLp T L2) :
    timeReflection T u =ᵐ[timeMeasure T] fun t => reflection (u t) :=
  timeLift_ae T reflection.toContinuousLinearMap u

theorem timeSolenoidalReflection_ae (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalReflection T u =ᵐ[timeMeasure T] fun t => solenoidalReflection (u t) :=
  timeLift_ae T solenoidalReflection.toContinuousLinearMap u

@[simp] theorem timeReflection_involutive (T : ℝ) (u : TimeLp T L2) :
    timeReflection T (timeReflection T u) = u := by
  apply Lp.ext
  filter_upwards [timeReflection_ae T (timeReflection T u), timeReflection_ae T u] with t h₁ h₂
  exact h₁.trans ((congrArg reflection h₂).trans (reflection_involutive (u t)))

@[simp] theorem timeSolenoidalReflection_involutive (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalReflection T (timeSolenoidalReflection T u) = u := by
  apply Lp.ext
  filter_upwards [timeSolenoidalReflection_ae T (timeSolenoidalReflection T u),
    timeSolenoidalReflection_ae T u] with t h₁ h₂
  exact h₁.trans ((congrArg solenoidalReflection h₂).trans (solenoidalReflection_involutive (u t)))

theorem timeReflection_initialTrace (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T L2) :
    initialTrace T hT (timeReflection T u) = reflection (initialTrace T hT u) :=
  initialTrace_timeLift T hT reflection.toContinuousLinearMap u

theorem timeReflection_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T L2) :
    primitiveTimeLp T hT (timeReflection T u) = timeReflection T (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT reflection.toContinuousLinearMap u

theorem timeSolenoidalReflection_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T)
    (u : TimeLp T solenoidalSpace) :
    primitiveTimeLp T hT (timeSolenoidalReflection T u) =
      timeSolenoidalReflection T (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT solenoidalReflection.toContinuousLinearMap u

end EulerMeanTimeReflection
