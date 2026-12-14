module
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
import Euler.CylinderScalarPrimitive
import Euler.SourceCylinderForcing
import Euler.SourceCylinderForward
import Euler.SourceNormalCoefficient
public import Euler.SourceCylinderForwardSobolev
public import Euler.SourceNormalResidualBounds
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The pressure estimate is for the actual normalized PDE pressure

All identities are algebraic identities of genuine continuous L² paths.
They use no derivative, extremum, or reciprocal bound for the time profile.
-/

noncomputable section

namespace EulerSourceNormalResidualBounds

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerSourceNormalCoefficient EulerCylinderScalarPrimitive EulerContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (M : SmoothCoefficientPath K (Space →L[ℝ] Space)) (m : SmoothCoefficientPath K Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)
  (g : C(K,ℝ)) (f v : C(K,CylinderL2 P Space))

theorem sourceResidual_weight :
    sourceResidual P M m cm hcm hm (weight g f) (weight g v) =
      weight g (sourceResidual P M m cm hcm hm f v) := by
  apply ContinuousMap.ext
  intro t
  change fullOperatorMap P (normalFunctional m cm hcm hm t)
      (g t • f t - (2 : ℝ) • fullOperatorMap P (M.field t) (g t • v t)) =
    g t • fullOperatorMap P (normalFunctional m cm hcm hm t)
      (f t - (2 : ℝ) • fullOperatorMap P (M.field t) (v t))
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  rw [mul_comm (2 : ℝ) (g t)]

theorem sourcePressure_weight :
    sourcePressure P M m cm hcm hm (weight g f) (weight g v) =
      weight g (sourcePressure P M m cm hcm hm f v) := by
  unfold sourcePressure
  rw [sourceResidual_weight]
  apply ContinuousMap.ext
  intro t
  exact (primitive P).map_smul (g t) (sourceResidual P M m cm hcm hm f v t)

end EulerSourceNormalResidualBounds

namespace EulerSourceCylinderEquation

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpCylinderRectangular EulerSourceCylinderForwardSobolev
  EulerSourceNormalResidualBounds EulerContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P Space S hS)) (a₀ : Supported P U S hS)
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)

variable (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

end EulerSourceCylinderEquation
