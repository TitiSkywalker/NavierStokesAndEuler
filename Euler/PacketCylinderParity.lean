module

public import Euler.CylinderFieldReflection
public import Euler.PacketCylinderField
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Literal joint parity is equivalent to parity of an actual cylinder-path witness. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerMetricTransport EulerCylinderFieldReflection EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

theorem reflection_neg_of_raw_odd (t : Icc (0 : ℝ) T)
    (h : ∀ x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ))) :
    reflection P (G.path t) = -G.path t := by
  simpa [neg_one_smul] using ((fun (c : ℝ)
      (h : ∀ x θ, raw (t,(-x,-θ)) = c • raw (t,(x,θ))) ↦ show reflection P (G.path t) = c • G.path t by
         apply reflection_of_representative P (G.path t) (pointField P G.path G.orbit t)
           (pointField_ae P G.path G.orbit t) c
         rintro ⟨x,z⟩
         obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z
         have he := h x θ
         rw [G.raw_eq t (-x) (-θ), G.raw_eq t x θ] at he
         simpa [AddCircle.coe_neg,hθ,Prod.neg_mk] using he) (-1) (by simpa [neg_one_smul] using h))

theorem raw_odd_of_reflection_neg t
    (h : reflection P (G.path t) = -G.path t) x θ :
    raw (t,(-x,-θ)) = -raw (t,(x,θ)) := by
  simpa [neg_one_smul] using ((fun (c : ℝ)
      h θ ↦ show raw (t,(-x,-θ)) = c • raw (t,(x,θ)) by
         rw [G.raw_eq t (-x) (-θ), G.raw_eq t x θ]
         simpa [AddCircle.coe_neg,Prod.neg_mk] using (representative_of_reflection P (G.path t) (pointField P G.path G.orbit t)
             (pointField_ae P G.path G.orbit t)
             (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)) c h (x,(θ : AddCircle P)))) (-1) (by simpa [neg_one_smul] using h) θ)

end EulerPacketCylinderField.Field
