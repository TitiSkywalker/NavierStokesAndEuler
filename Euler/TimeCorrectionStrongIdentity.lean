module

public import Euler.TimeCorrectionRestriction
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The constructed Bochner correction source is literally the higher-order nonlinear correction almost everywhere. -/

noncomputable section

namespace EulerTimeCorrectionStrongIdentity

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAsymmetricTransport
  EulerSobolevTransport EulerTimeLp EulerVolterraConvolution EulerTimeCorrectionSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine raw source is the literal transport of the actual higher-order representative plus the prescribed lower-order terms. -/
theorem rawSourceTime_transport_ae {s} hs T hT
    L hL
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    z
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s)) (U : TimeLp T (SobolevSpace period (s+1)))
    (hU : (fun t => truncateOperator period s (U t)) =ᵐ[timeMeasure T] extendPath T hT e) :
    (rawSourceTime period hs T hT L hL C0 C z r e U : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t => transportBilinear period hs L hL (extendPath T hT z t + U t) (U t) +
        extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t := by
  filter_upwards [rawSourceTime_ae period hs T hT L hL C0 C z r e U, hU] with t hA hu
  exact hA.trans (congrArg (fun v => v +
    extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t) ((congrArg (fun x => asymmetricTransport period hs L hL x (U t)) ((map_add (truncateOperator period s) (extendPath T hT z t) (U t)).trans
        (congrArg (fun x => truncateOperator period s (extendPath T hT z t)+x) hu) : truncateOperator period s (extendPath T hT z t + U t) =
        truncateOperator period s (extendPath T hT z t) + extendPath T hT e t)).symm.trans (asymmetricTransport_eq period hs L hL (extendPath T hT z t + U t) (U t))))

/-- The continuous transport velocity and its higher Sobolev representative have the same actual L² value almost everywhere. -/
theorem transport_velocity_value_ae {s} T hT
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s+1))) (e : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (U : TimeLp T (SobolevSpace period (s+1)))
    (hU : (fun t => truncateOperator period s (U t)) =ᵐ[timeMeasure T] extendPath T hT e) :
    (fun t => value period (truncateOperator period s (extendPath T hT z t) + extendPath T hT e t)) =ᵐ[timeMeasure T]
      fun t => value period (extendPath T hT z t + U t) := by
  filter_upwards [hU] with t ht
  rw [← ht]
  apply congrArg (value period) (map_add (truncateOperator period s) (extendPath T hT z t) (U t)).symm

end EulerTimeCorrectionStrongIdentity
