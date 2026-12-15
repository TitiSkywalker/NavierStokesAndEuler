module
import Euler.CylinderGraphGevrey
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Euler.CylinderJetGraphTrace
import Euler.CylinderPhysicalTensor
import Euler.SmoothFlowTimeGevrey
public import Euler.PacketGraphFlowFrequency
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The actual physical graph displacement and velocity obey the same
arbitrarily small exponent losses as the cylinder-to-graph L² bounds. -/

noncomputable section


namespace EulerPhysicalGraphFlowBounds

open Set Filter EulerLiftedGradientSpace EulerSmoothFlowGevrey
  EulerPacketGraphFlowFrequency EulerCylinderGraphGevrey EulerGevrey

private theorem radius_le_flowRadius (B R T : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    R ≤ flowRadius B R T R := by
  have h₁ : (1 : ℝ) ≤ 4*R+1 := by linarith
  have h₂ : R ≤ (1+B*T)*R+2 := by linarith [mul_nonneg (mul_nonneg hB hT) hR]
  have h := mul_le_mul h₁ h₂ hR (by positivity : 0 ≤ 4*R+1)
  simpa only [one_mul,flowRadius] using h

variable (P T : ℝ) [Fact (0 < P)]

end EulerPhysicalGraphFlowBounds
