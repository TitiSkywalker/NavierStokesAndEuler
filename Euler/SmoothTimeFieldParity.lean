module

public import Euler.SmoothTimeFieldTimeJets
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Algebra.Group.EvenFunction

@[expose] public section

/-! Spatial derivatives and genuine within-time derivatives preserve
the expected parity, including the closed interval's endpoints. -/

noncomputable section

namespace SmoothTimeField

open Set ContinuousLinearMap EulerVolterraConvolution
open scoped ContDiff

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fderiv_even_of_odd (f : E → V) (hf : ContDiff ℝ ∞ f) (ho : Function.Odd f) :
    Function.Even (fderiv ℝ f) := by
  intro x
  have hfd : fderiv ℝ (-f ·) x = -fderiv ℝ f x := (((hf.differentiable (by simp) x).hasFDerivAt).neg).fderiv
  exact neg_injective (show -fderiv ℝ f x = -fderiv ℝ f (-x) by simpa [Function.comp_def,(funext ho : (fun y => f (-y)) = fun y => -f y),hfd,comp_neg,comp_id] using (((hf.differentiable (by simp) (-x)).hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).neg)).fderiv).symm

theorem TimeDerivative.odd {T} {hT}
    {A A1}
    (hd : TimeDerivative T hT A A1) (hTpos : 0 < T)
    (ho : ∀ t, Function.Odd (A.field t : E → V)) t :
    Function.Odd (A1.field t : E → V) := by
  intro x
  have h1 := hd t (-x)
  rw [(funext fun r => ho (projIcc 0 T hT r) x : (A.realField T hT · (-x)) = fun r => -A.realField T hT r x)] at h1
  have hs := uniqueDiffOn_Icc hTpos (t : ℝ) t.property
  exact (h1.derivWithin hs).symm.trans (((hd t x).neg).derivWithin hs)

end SmoothTimeField
