module
public import Euler.MeanPacketForcingAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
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
public import Euler.MeanPacketProvider
public import Euler.LpSmoothCoefficientContinuity
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual multiplication closure for admissible mean forcing. -/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set EulerSmoothLimit EulerMeanCoefficients EulerPacketProfileRecursion
  EulerLpSmoothCoefficientProduct

variable {D : Data} {raw : VectorField}

/-- Multiplying the raw field by a genuinely bounded smooth coefficient path
preserves all actual L² spatial jets and their time continuity. -/
def multiply (G : Forcing D raw) (A : SmoothCoefficientPath (Icc (0 : ℝ) D.T) (Space →L[ℝ] Space)) :
    Forcing D (fun z => A.field (D.clamp z.1) z.2.1 (raw z)) :=
  ofSlices (fun r => product A (D.clamp r) (G.slices r))
    (fun n => by
      simpa only [Data.clamp_coe] using continuous_product_jet A
        (fun t : Icc (0 : ℝ) D.T => G.slices t) G.jets_continuous n)
    (fun t x θ => by rw [G.raw_eq t x θ]; rfl)

end EulerMeanPacketProvider.Forcing
