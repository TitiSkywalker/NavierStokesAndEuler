module

public import Euler.SmoothBanachFlow
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Group.EvenFunction

@[expose] public section

/-! Odd prescribed velocity gives an odd actual Picard flow and inverse.
The symmetry is proved by uniqueness of the genuine ODE solution. -/

noncomputable section

namespace EulerBoundedLipschitzFlow.Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : Data E)

theorem flow_odd (ho : ∀ t, Function.Odd (V.velocity t)) s t : Function.Odd (V.flow s t) := by
  intro x
  exact (congrFun (V.flow_unique s (-x) (-V.flow s · x)
      (fun r => by
        rw [ho r]
        exact (V.flow_hasDerivAt s r x).neg)
      (by rw [V.flow_initial])) t).symm

theorem forward_odd (ho : ∀ t, Function.Odd (V.velocity t)) t :
    Function.Odd (V.forward t) := V.flow_odd ho 0 t

end EulerBoundedLipschitzFlow.Data

namespace EulerSmoothBanachFlow

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

theorem forward_odd (ho : ∀ t, Function.Odd (A.field t : E → E)) t :
    Function.Odd ((flowData T hT A).forward t) :=
  (flowData T hT A).forward_odd (fun r => ho (projIcc 0 T hT r)) t

end EulerSmoothBanachFlow
