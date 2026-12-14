module
public import Euler.SmoothPathTimeJets
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Euler.LpDerivativeBundling
public import Euler.LpFiniteTensorReconstruction
public import Euler.LpMultilinearBundling
public import Euler.TimeLpMap
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Joint time-space differentiability of a genuine smooth family of
continuous paths, and the actual mixed derivative of its spatial Jacobian. -/

noncomputable section


open scoped ContDiff Topology

namespace EulerSmoothPathJoint

open Set Filter EulerVolterraConvolution EulerSmoothPathTimeJets

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : E → C(Icc (0 : ℝ) T,V))

variable (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)

end EulerSmoothPathJoint
