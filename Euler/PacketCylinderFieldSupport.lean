module

public import Euler.PacketCylinderField
public import Euler.CylinderLocalSupport
public import Euler.CylinderPathProductSupport
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Support of a raw packet witness is exactly support of its actual L² path. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpSupportedSubspace EulerMetricTransport

variable {P T : ℝ} [Fact (0 < P)] {raw : EulerPacketProfileRecursion.VectorField}
  (G : Field P T raw) (S : Set Space) (hS : MeasurableSet S)

theorem supported_of_raw_zero
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) : G.path t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (G.path t)).mpr
  filter_upwards [pointField_ae P G.path G.orbit t] with z hz hzs
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have he := G.raw_eq t z.1 θ
  rw [hθ] at he
  exact hz.trans (he.symm.trans (h t z.1 hzs θ))

end EulerPacketCylinderField.Field
