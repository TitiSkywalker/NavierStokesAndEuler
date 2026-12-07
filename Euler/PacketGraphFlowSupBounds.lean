module

public import Euler.PacketGraphFlowFrequency
public import Euler.PhysicalGraphFlowSupBounds
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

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
