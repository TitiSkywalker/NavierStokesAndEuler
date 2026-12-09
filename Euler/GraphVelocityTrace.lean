module

public import Euler.GraphInvariantFlow
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-! A graph-tangent lifted velocity has the same ordinary divergence
as its three-dimensional graph restriction. This identifies the
volume-preservation hypothesis for the actual physical-label flow. -/

noncomputable section

namespace EulerGraphInvariantFlow

open ContinuousLinearMap EulerLiftedGradientSpace

variable (k : ℝ) (m : Vector3) (f : LiftTangent → LiftTangent)

def graphVelocity (x : Vector3) : Vector3 := (f (graphLinear k m x)).1

theorem graphVelocity_trace_zero (hf : Differentiable ℝ f)
    (hgraph : ∀ z, graphConstraint k m (f z)=0)
    (hdiv : ∀ z, LinearMap.trace ℝ LiftTangent (fderiv ℝ f z).toLinearMap=0)
    x :
    LinearMap.trace ℝ Vector3 (fderiv ℝ (graphVelocity k m f) x).toLinearMap=0 := by
  rw [(fun hf
      hgraph x ↦ show LinearMap.trace ℝ Vector3 (fderiv ℝ (graphVelocity k m f) x).toLinearMap =
        LinearMap.trace ℝ LiftTangent (fderiv ℝ f (graphLinear k m x)).toLinearMap by
      let J := graphLinear k m
      let F := fst ℝ Vector3 ℝ
      let D := fderiv ℝ f (J x)
      have hg := (F.hasFDerivAt.comp x ((hf (J x)).hasFDerivAt.comp x J.hasFDerivAt)).fderiv
      change fderiv ℝ (graphVelocity k m f) x = F.comp (D.comp J) at hg
      rw [hg]
      calc
        _ = LinearMap.trace ℝ LiftTangent (J.comp (F.comp D)).toLinearMap :=
          LinearMap.trace_comp_comm' J.toLinearMap (F.comp D).toLinearMap
        _ = LinearMap.trace ℝ LiftTangent D.toLinearMap := by rw [← (show D = J.comp (F.comp D) by
            have hd := ((J.comp F).hasFDerivAt.comp (J x) (hf (J x)).hasFDerivAt).fderiv
            rw [(show (J.comp F) ∘ f = f by
                funext z
                apply Prod.ext
                · rfl
                · exact (sub_eq_zero.1 (hgraph z)).symm)] at hd
            exact hd)]) hf hgraph]
  exact hdiv _

end EulerGraphInvariantFlow
