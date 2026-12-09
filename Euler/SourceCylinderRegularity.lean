module

public import Euler.LpCylinderUnweightedForward
public import Euler.SourceCylinderEquation
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Genuine mixed regularity of the solved physical forward fields

The actual coordinate solve and its ordinary right side have smooth mixed
translation orbits. Applying the physical frame then gives this same
regularity for the velocity and its true time derivative. These statements
are proved from the data, not included in the solution interface.
-/

noncomputable section

namespace EulerSourceCylinderEquation

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerSourceForwardCoefficient EulerSourceCylinderForcing
open scoped ContDiff BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set Space) (hS : MeasurableSet S) (hSc : IsCompact S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported period E S hS)) (a₀ : Supported period U S hS)
  (hf : ContDiff ℝ ∞ (fun a => pathTranslate period a (includePath period S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a => translate period a (a₀ : CylinderL2 period U)))

include hSc hf ha₀

theorem coordinates_contDiff :
    ContDiff ℝ ∞ (fun a => pathTranslate period a (includePath period S hS
      (coordinates period S hS T hT Q Q₁ c hc hQ f a₀))) :=
  EulerLpCylinderRegularForward.unweighted_solution_contDiff period T hT S hS hSc
    (sourceGenerator Q Q₁ c hc hQ) (sourceGenerator_translation_contDiff Q Q₁ c hc hQ)
    (projectedForcing period S hS Q c hc hQ f) a₀
    (projectedForcing_contDiff period S hS Q c hc hQ f hf) ha₀

theorem coordinateDerivative_contDiff :
    ContDiff ℝ ∞ (fun a => pathTranslate period a (includePath period S hS
      (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀))) := by
  have hu := coordinates_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀
  simpa [coordinateDerivative,map_add] using (supported_product_orbit_contDiff period (sourceGenerator Q Q₁ c hc hQ)
      (sourceGenerator_translation_contDiff Q Q₁ c hc hQ) S hS
      (coordinates period S hS T hT Q Q₁ c hc hQ f a₀) hu).add (projectedForcing_contDiff period S hS Q c hc hQ f hf)

theorem velocity_contDiff :
    ContDiff ℝ ∞ (fun a => pathTranslate period a (includePath period S hS
      (velocity period S hS T hT Q Q₁ c hc hQ f a₀))) :=
  physicalVelocity_contDiff period S hS Q (coordinates period S hS T hT Q Q₁ c hc hQ f a₀)
    (coordinates_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀)

theorem velocityDerivative_contDiff :
    ContDiff ℝ ∞ (fun a => pathTranslate period a (includePath period S hS
      (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀))) := by
  simpa [velocityDerivative,map_add] using (supported_product_orbit_contDiff period Q₁.field Q₁.translation_contDiff S hS
      (coordinates period S hS T hT Q Q₁ c hc hQ f a₀) (coordinates_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀)).add (supported_product_orbit_contDiff period Q.field Q.translation_contDiff S hS
      (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀) (coordinateDerivative_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀))

end EulerSourceCylinderEquation
