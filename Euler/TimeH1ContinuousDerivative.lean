module

public import Euler.TimeH1PointwiseBounds
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Euler.VolterraConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Continuous derivatives upgrade genuine time-H¹ paths to classical paths

If the actual L² derivative has a continuous representative, terminal
integration constructs a C¹ extension agreeing with the original AC path.
Thus the time derivative holds at every interior time and within the closed
interval at both endpoints.
-/

noncomputable section

namespace EulerTimeH1ContinuousDerivative

open Set MeasureTheory EulerTimeLp EulerTerminalTimePrimitive EulerTimeH1PointwiseBounds
  EulerVolterraConvolution
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating the genuine continuous derivative after clamping time. -/
def continuousIntegral (T : ℝ) (hT : 0 ≤ T) (q : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E :=
  ∫ r in T..t, extendPath T hT q r

/-- This concrete integral has the prescribed derivative everywhere. -/
theorem continuousIntegral_hasDerivAt T hT
    (q : C(Icc (0 : ℝ) T, E)) t :
    HasDerivAt (continuousIntegral T hT q) (extendPath T hT q t) t := by
  have hq := extendPath_continuous T hT q
  exact intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable T t)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

/-- The actual derivative is classical throughout the closed time interval,
interpreting endpoint derivatives within that interval. -/
theorem hasDerivWithinAt_of_continuous_representative T hT
    (q : TimeLp T E) qC
    (hq : (q : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT qC)
    η (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ r ∂timeMeasure T, HasDerivAt η (q r) r)
    t :
    HasDerivWithinAt η (qC t) (Icc (0 : ℝ) T) t := by
  simpa [extendPath, projIcc_of_mem hT t.property] using ((((continuousIntegral_hasDerivAt T hT qC t).add_const (η T)).hasDerivWithinAt : HasDerivWithinAt (continuousIntegral T hT qC ·+η T)
      (extendPath T hT qC t) (Icc (0 : ℝ) T) t).congr_of_mem
      (fun r hr => (fun T hT
        (q : TimeLp T E) qC
        (hq : (q : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT qC)
        η (hη : AbsolutelyContinuousOnInterval η 0 T)
        (hder : ∀ᵐ r ∂timeMeasure T, HasDerivAt η (q r) r)
        t (ht : t ∈ Icc (0 : ℝ) T) ↦ show η t = continuousIntegral T hT qC t + η T by
          exact (eq_primitive_add_terminal T hT q η hη hder t ht).trans
            (congrArg (fun z => z+η T) ((show continuousIntegral T hT qC t = realPrimitive T q t by
                exact eq_realPrimitive_of_ac_hasDerivAt_ae T hT q (continuousIntegral T hT qC) (((fun q ↦ show ContDiff ℝ 1 (continuousIntegral T hT q) by
                    apply contDiff_one_iff_deriv.2
                    refine ⟨fun t => (continuousIntegral_hasDerivAt T hT q t).differentiableAt, ?_⟩
                    exact (funext (fun t => (continuousIntegral_hasDerivAt T hT q t).deriv) : deriv (continuousIntegral T hT q) = extendPath T hT q).symm ▸ extendPath_continuous T hT q) qC).contDiffOn.absolutelyContinuousOnInterval : AbsolutelyContinuousOnInterval (continuousIntegral T hT qC) 0 T) (show ∀ᵐ r ∂timeMeasure T, HasDerivAt (continuousIntegral T hT qC) (q r) r by
                    filter_upwards [hq] with r hr
                    exact (continuousIntegral_hasDerivAt T hT qC r).congr_deriv hr.symm)
                  (by simp [continuousIntegral, intervalIntegral.integral_same]) t ht)).symm)) T hT q qC hq η hη hder r hr) t.property)

end EulerTimeH1ContinuousDerivative
