module

public import Euler.BoundedFlowContinuity
public import Init.Core
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Periodicity of the prescribed velocity gives exact translation
equivariance of the constructed global flow, by ODE uniqueness. -/

noncomputable section

namespace EulerBoundedLipschitzFlow.Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : Data E)

theorem flow_add_eq c (hc : ∀ t x, V.velocity t (x+c)=V.velocity t x)
    s t x : V.flow s t (x+c)=V.flow s t x+c := by
  exact (congrFun (V.flow_unique s (x+c) (V.flow s · x+c)
      (fun r => by simpa [hc] using (V.flow_hasDerivAt s r x).add_const c)
      (by rw [V.flow_initial])) t).symm

end EulerBoundedLipschitzFlow.Data
