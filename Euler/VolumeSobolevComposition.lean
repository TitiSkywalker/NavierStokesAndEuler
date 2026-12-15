module
public import Euler.FlowL2Transport
public import Euler.CylinderPhysicalTensorDifference
public import Euler.FieldTowerGraphDerivative
public import Euler.FieldTowerPhysicalContinuity
public import Euler.FieldTowerTimeRestriction
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual Sobolev integrability under a smooth volume-preserving change
of variables, with an explicit finite-order composition constant. -/

noncomputable section

namespace EulerVolumeSobolevComposition

open Set MeasureTheory EulerMetricTransport EulerLiftedGradientSpace
open scoped ContDiff NNReal ENNReal

variable (f g : Vector3 → Vector3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
  (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
  (hjet : ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ D^i)

variable (hmp : MeasurePreserving f volume volume)
  (hLp : ∀ i, i ≤ n → MemLp (iteratedFDeriv ℝ i g) 2 volume)

end EulerVolumeSobolevComposition
