module
public import Euler.SobolevMetricTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Probability.Kernel.Defs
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
import Euler.TimeLp
import Euler.VolterraConvolution
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Genuine time-continuous transport operators at the H¹→L² metric-energy level. -/

noncomputable section

namespace EulerTransportL2Time

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevMetricTransport
  EulerSobolevL2Product EulerSobolevTransport EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A named local normed-group instance for the actual Sobolev scale. -/
local instance transportL2Group (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- A named local real normed-space instance for the actual Sobolev scale. -/
local instance transportL2Space (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual lifted transport as a bounded bilinear map Hq×H¹→L² for q≥3. -/
def transportL2Bilinear {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 1 →L[ℝ] LiftL2 period :=
  ∑ i : Fin 4, (scalarProductBilinear period hq (velocityComponents κ m i)).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period q))
    ((valueOperator period 0).comp (derivativeOperator period 0 i))

/-- This actual bilinear map is exactly the transport operator used in the proved metric cancellation. -/
theorem transportL2Bilinear_apply {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (z : SobolevSpace period q) : transportL2Bilinear period hq κ m z = transportOperator period hq κ m z := by
  apply ContinuousLinearMap.ext
  intro e
  simp only [transportL2Bilinear, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, transportOperator]

/-- A continuous actual velocity determines the time-continuous H¹→L² transport operator path. -/
def transportL2Path {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3) (T : ℝ)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period) :=
  (transportL2Bilinear period hq κ m).compLeftContinuous ℝ (Icc (0 : ℝ) T) z

/-- The actual transport path has exactly the pointwise metric-energy operator. -/
theorem transportL2Path_apply {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3) (T : ℝ)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : Icc (0 : ℝ) T) :
    transportL2Path period hq κ m T z t = transportOperator period hq κ m (z t) :=
  transportL2Bilinear_apply period hq κ m (z t)

end EulerTransportL2Time
