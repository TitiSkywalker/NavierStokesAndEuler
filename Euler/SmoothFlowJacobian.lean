module

public import Euler.ContinuousInverseDerivative
public import Euler.SmoothBanachFlow
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open ContinuousLinearMap

@[expose] public section

/-!
# The genuine invertible Jacobian of the constructed nonlinear flow

Differentiating the path-space equation identifies its derivative with
the actual homogeneous linear evolution. The already constructed inverse
flow is therefore differentiable and smooth; its derivative is the actual
inverse fundamental operator, without an independent inverse assumption.
-/

noncomputable section


open scoped ContDiff Topology

namespace EulerSmoothBanachFlow
open scoped ContDiff Topology

open Set EulerContinuousTimeIntegral EulerLinearDuhamel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

def jacobianEvolution (x : E) :
    Evolution T hT (A.derivative.superposition (pathFamily T hT A x)) :=
  constructedEvolution T hT (A.derivative.superposition (pathFamily T hT A x))

theorem forward_hasFDerivAt_label (t : Icc (0 : ℝ) T) x :
    HasFDerivAt ((flowData T hT A).forward t ·)
      ((jacobianEvolution T hT A x).forward t) x := by
  have h := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp x
    (((pathFamily_contDiff T hT A).differentiable (by simp) x).hasFDerivAt)
  rw [(fun x ↦ show fderiv ℝ (pathFamily T hT A) x = (jacobianEvolution T hT A x).initialOperator by
      have hc := (pathOperator_hasFDerivAt T hT A (pathFamily T hT A x)).comp x (((pathFamily_contDiff T hT A).differentiable (by simp) x).hasFDerivAt)
      rw [(funext (pathOperator_pathFamily T hT A) : (pathOperator T hT A) ∘ pathFamily T hT A =
          (const ℝ (Icc (0 : ℝ) T)))] at hc
      apply ContinuousLinearMap.ext
      intro v
      apply (jacobianEvolution T hT A x).volterraOperator_injective
      rw [(fun {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}
          (U : Evolution T hT B) v ↦ show volterraOperator T hT B (U.initialOperator v) =
            (const ℝ (Icc (0 : ℝ) T)) v by
          have h := U.solution_integral 0 v
          simp only [U.solution_eq_operators, map_zero, add_zero] at h
          exact sub_eq_iff_eq_add.2 h)]
      exact congrArg (fun L => L v) (hc.unique (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
          (E := E) (F := C(Icc (0 : ℝ) T,E)) (x := x)
          (const ℝ (Icc (0 : ℝ) T))))), (fun x t ↦ show (ContinuousMap.evalCLM ℝ t).comp (jacobianEvolution T hT A x).initialOperator =
        (jacobianEvolution T hT A x).forward t by
      apply ContinuousLinearMap.ext
      intro v
      change (jacobianEvolution T hT A x).forward t
        ((jacobianEvolution T hT A x).backward ⟨0,le_rfl,hT⟩ v) = _
      rw [(fun x ↦ show (jacobianEvolution T hT A x).backward ⟨0,le_rfl,hT⟩ = ContinuousLinearMap.id ℝ E by
          have h := (jacobianEvolution T hT A x).backward_forward ⟨0,le_rfl,hT⟩
          simpa [jacobianEvolution, constructedEvolution_initial, comp_id] using h), id_apply])] at h
  apply h

theorem forward_fderiv (t : Icc (0 : ℝ) T) x :
    fderiv ℝ ((flowData T hT A).forward t ·) x =
      (jacobianEvolution T hT A x).forward t :=
  (forward_hasFDerivAt_label T hT A t x).fderiv

end EulerSmoothBanachFlow
