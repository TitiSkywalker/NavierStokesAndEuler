module

public import Euler.MeanBoundaryOperator
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The curl of a differentiable field has support inside the support of that
field. This elementary locality fact does not assume spatial norm bounds. -/

namespace EulerMeanCutoffCurl

open EulerSmoothLimit EulerMeanBoundary

theorem tsupport_vectorCurl_subset f (hf : Differentiable ℝ f) :
    tsupport (vectorCurl f) ⊆ tsupport f := by
  rw [(funext (fun x => vectorCurl_eq_matrix f x (hf x)) : vectorCurl f = curlMatrix ∘ fderiv ℝ f)]
  exact (tsupport_comp_subset (show curlMatrix 0 = 0 by
      ext i
      simp [curlMatrix]) (fderiv ℝ f)).trans (tsupport_fderiv_subset ℝ)

end EulerMeanCutoffCurl
