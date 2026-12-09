module

public import Euler.PacketCylinderKnownJets
public import Euler.PacketCylinderFieldSupport
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Actual spatial jets outside a closed support and for angle-independent fields. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Filter ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped Topology ContDiff

/-- Precisely the spatial parts of the jet that occur in the packet nonlinearities. -/
structure AngleIndependentJet (J : ℝ → VectorJet) : Prop where
  value : ∀ θ, (J θ).1 = (J 0).1
  spatial : ∀ θ v, (J θ).2 (spatialInjection v) = (J 0).2 (spatialInjection v)
  angular : ∀ θ, (J θ).2 angleDirection = 0

namespace AngleIndependentJet

theorem zero : AngleIndependentJet (fun _ => (0 : VectorJet)) where
  value _ := rfl
  spatial _ _ := rfl
  angular _ := rfl

theorem add {J K} (hJ : AngleIndependentJet J) (hK : AngleIndependentJet K) :
    AngleIndependentJet (fun θ => J θ+K θ) where
  value θ := by
    change (J θ).1+(K θ).1 = (J 0).1+(K 0).1
    rw [hJ.value,hK.value]
  spatial θ v := by
    change (J θ).2 (spatialInjection v)+(K θ).2 (spatialInjection v) =
      (J 0).2 (spatialInjection v)+(K 0).2 (spatialInjection v)
    rw [hJ.spatial,hK.spatial]
  angular θ := by
    change (J θ).2 angleDirection+(K θ).2 angleDirection = 0
    rw [hJ.angular,hK.angular,add_zero]

end AngleIndependentJet

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

theorem raw_fderiv_zero_outside S (hS : IsClosed S)
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) x (hx : x ∉ S) θ :
    fderiv ℝ (fun y => raw (t,y)) (x,θ) = 0 := by
  simpa [fderiv_const_apply] using (show (fun y => raw (t,y)) =ᶠ[𝓝 (x,θ)] fun _ => (0 : Space) by
      filter_upwards [((hS.isOpen_compl.preimage continuous_fst).mem_nhds hx : {y | y.1 ∉ S} ∈ 𝓝 (x,θ))] with y hy
      exact h t y.1 hy y.2).fderiv_eq (𝕜 := ℝ)

theorem slicedJet_angleIndependent_of_support s S (hS : IsClosed S)
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) x (hx : x ∉ S) :
    AngleIndependentJet (fun θ => slicedJet s raw (t,(x,θ))) where
  value θ := by
    change raw (t,(x,θ)) = raw (t,(x,0))
    rw [h t x hx θ,h t x hx 0]
  spatial θ v := by
    rw [slicedJet_space,slicedJet_space,raw_fderiv_zero_outside S hS h t x hx θ,
      raw_fderiv_zero_outside S hS h t x hx 0]
  angular θ := by
    rw [slicedJet_angle,raw_fderiv_zero_outside S hS h t x hx θ,zero_apply]

theorem Field.raw_fderiv_of_angleIndependent (G : Field P T raw)
    (h : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = raw (t,(x,0)))
    (t : Icc (0 : ℝ) T) x θ :
    fderiv ℝ (fun y => raw (t,y)) (x,θ) =
      (fderiv ℝ (fun y => raw (t,(y,0))) x).comp (fst ℝ Space ℝ) := by
  rw [(funext (fun y => h t y.1 y.2) : (fun y => raw (t,y)) = fun y => raw (t,(y.1,0)))]
  exact ((((G.raw_smooth t).comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ ∞ (fun y => raw (t,(y,0)))).differentiable (by simp) x).hasFDerivAt.comp (x,θ)
      (fst ℝ Space ℝ).hasFDerivAt).fderiv

theorem Field.slicedJet_angleIndependent (G : Field P T raw) s
    (h : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = raw (t,(x,0)))
    (t : Icc (0 : ℝ) T) x :
    AngleIndependentJet (fun θ => slicedJet s raw (t,(x,θ))) where
  value θ := h t x θ
  spatial θ v := by
    rw [slicedJet_space,slicedJet_space,G.raw_fderiv_of_angleIndependent h t x θ,
      G.raw_fderiv_of_angleIndependent h t x 0]
  angular θ := by
    rw [slicedJet_angle,G.raw_fderiv_of_angleIndependent h t x θ]
    change (fderiv ℝ (fun y => raw (t,(y,0))) x) 0 = 0
    exact map_zero _

end EulerPacketCylinderField
