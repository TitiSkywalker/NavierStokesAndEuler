module
public import Euler.PacketScaledVelocitySystem
public import Euler.ClosedIntervalDerivativeExtension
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
public import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
The actual closed-interval packet equations feed the checked scalar
amplification theorem.  Endpoint derivatives are extended explicitly; only
the first two physical transport rows enter the comparison.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketStage EulerPacketPerturbation
  EulerClosedIntervalDerivativeExtension

end EulerPacketMovingFrame
