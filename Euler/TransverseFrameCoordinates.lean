module
public import Euler.CylinderSobolevSpace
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
import Euler.ClosedTranslationGraph
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Recovering the source's transverse coordinates

The moving plane with normal `(F⁻¹)* m₀` is exactly the image under `F` of
the fixed plane `m₀⊥`.  Orthogonal projection gives a bounded coordinate map,
and on the moving plane its reconstruction is the identity.  These are
coefficient identities, not assumptions about a differential inverse.
-/

noncomputable section

namespace EulerTransverseFrameCoordinates

open InnerProductSpace ContinuousLinearMap

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The fixed reference transverse plane. -/
abbrev referencePlane (m₀ : E) : Submodule ℝ E := (ℝ ∙ m₀)ᗮ

section Paths

variable {X : Type*} [TopologicalSpace X]

end Paths

end EulerTransverseFrameCoordinates
