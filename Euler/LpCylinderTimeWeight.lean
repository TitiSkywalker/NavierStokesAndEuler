module
public import Euler.LpCylinderRectangular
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
public import Euler.ContinuousTimeWeight
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual scalar time weighting commutes with cylinder inclusion, translations, and rectangular multiplication. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (S : Set Space) (hS : MeasurableSet S) (g : C(K,ℝ))

theorem supportedMultiplier_weight (A : C(K,Space →ᵇ E →L[ℝ] F))
    (u : C(K,Supported period E S hS)) :
    supportedMultiplierMap period S hS A (weight g u) =
      weight g (supportedMultiplierMap period S hS A u) := by
  apply ContinuousMap.ext
  intro t
  exact (supportedOperatorMap period S hS (A t)).map_smul (g t) (u t)

theorem include_weight (u : C(K,Supported period E S hS)) :
    includePath period S hS (weight g u) = weight g (includePath period S hS u) := rfl

theorem translate_weight (a : LiftTangent) (u : C(K,CylinderL2 period E)) :
    pathTranslate period a (weight g u) = weight g (pathTranslate period a u) := by
  apply ContinuousMap.ext
  intro t
  exact (translate period a).map_smul (g t) (u t)

theorem translate_normalize (hg : ∀ t, 0 < g t) (a : LiftTangent) (u : C(K,CylinderL2 period E)) :
    pathTranslate period a (normalize g hg u) = normalize g hg (pathTranslate period a u) :=
  translate_weight period (reciprocal g hg) a u

end EulerLpCylinderRectangular
