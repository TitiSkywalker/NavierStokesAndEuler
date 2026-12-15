module
public import Euler.SmoothBanachFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Odd prescribed velocity gives an odd actual Picard flow and inverse.
The symmetry is proved by uniqueness of the genuine ODE solution. -/

noncomputable section

namespace EulerBoundedLipschitzFlow.Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : EulerBoundedLipschitzFlow.Data E)

theorem flow_odd (ho : ∀ t, Function.Odd (V.velocity t)) (s t : ℝ) : Function.Odd (V.flow s t) := by
  intro x
  have he := V.flow_unique s (-x) (fun r => -V.flow s r x)
    (fun r => by
      rw [ho r]
      exact (V.flow_hasDerivAt s r x).neg)
    (by rw [V.flow_initial])
  exact (congrFun he t).symm

theorem forward_odd (ho : ∀ t, Function.Odd (V.velocity t)) (t : ℝ) :
    Function.Odd (V.forward t) := V.flow_odd ho 0 t

end EulerBoundedLipschitzFlow.Data

namespace EulerSmoothBanachFlow

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

theorem forward_odd (ho : ∀ t, Function.Odd (A.field t : E → E)) (t : ℝ) :
    Function.Odd ((flowData T hT A).forward t) :=
  (flowData T hT A).forward_odd (fun r => ho (projIcc 0 T hT r)) t

end EulerSmoothBanachFlow
