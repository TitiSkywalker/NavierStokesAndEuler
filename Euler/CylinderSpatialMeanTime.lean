module
public import Euler.CylinderSpatialMeanPath
import Euler.MeanGradientTestSpace
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Homotopy.Basic
public import Euler.CylinderSpatialMeanRepresentative
public import Euler.CylinderTimeRegularity
public import Euler.MeanSmoothRepresentative
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The literal angular mean of a solved cylinder path is an actual smooth spatial L² path. -/

noncomputable section

namespace EulerCylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerCylinderSmoothOrbit EulerLpCylinderTranslation
  EulerCylinderSpatialEmbedding EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

include hp

/-- The ordinary L² time path represents the actual angular integral at every time. -/
theorem pathMean_pointField_ae (t : K) :
    (pathMean P p t : Space → Space) =ᵐ[volume] rawMean P (pointField P p hp t) := by
  have h := mean_ae_rawMean P (sobolevPath P 3 p hp t) (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t))
    (by simpa only [sobolevPath_value] using pointField_ae P p hp t)
  simpa only [pathMean_apply, sobolevPath_value] using h

theorem mean_slice_orbit (t : K) :
    EulerMeanSmoothRepresentative.SmoothOrbit (pathMean P p t) := by
  have h := (ContinuousMap.evalCLM ℝ t).contDiff.comp (pathMean_orbit_contDiff P p hp)
  exact h

/-- Uniqueness identifies the mean solver's ordinary representative with the literal integral. -/
theorem mean_pointField_eq (t : K) :
    EulerMeanSmoothRepresentative.representative (pathMean P p t) (mean_slice_orbit P p hp t) =
      rawMean P (pointField P p hp t) := by
  apply EulerMeanSmoothRepresentative.representative_unique
  · exact rawMean_continuous P (sobolevPath P 3 p hp t) (pointField P p hp t)
      (smoothField_continuous P _ (pointField_smooth P p hp t))
      (by simpa only [sobolevPath_value] using pointField_ae P p hp t)
  · exact pathMean_pointField_ae P p hp t

end EulerCylinderSpatialMean
