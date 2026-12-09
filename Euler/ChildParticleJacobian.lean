module

public import Euler.ChildParticleTime
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-! Exact Jacobian composition for the child displacement. -/

noncomputable section

namespace EulerChildParticleTime

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem displacement_det_one [FiniteDimensional ℝ E]
    P D (t : K)
    (hP : ∀ y, (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) y).det=1)
    (hD : ∀ y, (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) y).det=1)
    x :
    (ContinuousLinearMap.id ℝ E + fderiv ℝ ((displacement P D).field t : E → E) x).det=1 := by
  rw [(fun (P D : SmoothTimeField K E E) t x ↦ show ContinuousLinearMap.id ℝ E + fderiv ℝ ((displacement P D).field t : E → E) x =
        (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).comp
          (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x) by
      apply ((hasFDerivAt_id x).add
          (((displacement P D).smooth t).differentiable (by simp) x).hasFDerivAt).unique
      apply (((hasFDerivAt_id (x+D.field t x)).add
          ((P.smooth t).differentiable (by simp) (x+D.field t x)).hasFDerivAt).comp x ((hasFDerivAt_id x).add ((D.smooth t).differentiable (by simp) x).hasFDerivAt)).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (map_composition P D t ·))]
  change LinearMap.det
    ((ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).toLinearMap.comp
      (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x).toLinearMap)=1
  rw [LinearMap.det_comp]
  change (ContinuousLinearMap.id ℝ E + fderiv ℝ (P.field t : E → E) (x+D.field t x)).det *
    (ContinuousLinearMap.id ℝ E + fderiv ℝ (D.field t : E → E) x).det=1
  rw [hP,hD,mul_one]

end EulerChildParticleTime
