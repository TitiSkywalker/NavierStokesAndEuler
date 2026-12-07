module

public import Euler.PacketCylinderJetParity
public import Euler.PacketCylinderAngularRegularity
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Literal angular averaging preserves the joint odd parity of a genuine periodic field. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerSmoothLimit EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

include G in
theorem angleMean_odd (hodd : JointOdd T raw) :
    JointOdd T (EulerPacketProfileRecursion.angleMean P raw) := by
  intro t x θ
  have he : (fun s : ℝ => raw (t,(-x,s))) = fun s : ℝ => -raw (t,(x,-s)) := by
    funext s
    simpa only [neg_neg] using hodd t x (-s)
  have hs := (G.raw_periodic t x).intervalIntegral_add_eq (-P) 0
  simp only [neg_add_cancel,zero_add] at hs
  change P⁻¹ • (∫ s in (0 : ℝ)..P,raw (t,(-x,s))) =
    -(P⁻¹ • (∫ s in (0 : ℝ)..P,raw (t,(x,s))))
  rw [he,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (f := fun s : ℝ => raw (t,(x,s))),neg_zero,hs,smul_neg]

end EulerPacketCylinderField.Field
