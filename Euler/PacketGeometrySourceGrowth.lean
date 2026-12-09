module

public import Euler.PacketGeometryAssembly
public import Euler.PacketSourcePropagator
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Subtype.Order
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! The physical geometry theorem supplies the actual weighted-growth
input used by the source packet budgets.  The only bridge hypotheses are
literal interval, strain, and normal identities. -/

noncomputable section

namespace EulerPacketGeometrySourceGrowth

open Set InnerProductSpace EulerSmoothLimit EulerPacketMovingFrame
  EulerPacketMovingFrame.PhysicalGeometryData EulerPacketSourcePropagator
  EulerTransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U) {Ω : Set Space} (G : PhysicalGeometryData {x : Space // x ∈ Ω})
  {F F₁ Z Z₁ : ℝ → ℝ} (H : PhysicalGeometryConclusion G F F₁ Z Z₁)

def growthProfile : C(Icc (0 : ℝ) D.T,ℝ) where
  toFun t := Z ((G.a/G.ε)*t)
  continuous_toFun := (continuous_iff_continuousAt.2
    (fun t => (H.Z_derivative t).continuousAt)).comp
      (continuous_const.mul continuous_subtype_val)

theorem growthProfile_eq_physical t :
    growthProfile D G H t = physicalProfile Z G.t₀ G.a G.ε (G.t₀+t) := by simp [growthProfile, ContinuousMap.coe_mk, physicalProfile, scaledTime, add_sub_cancel_left]

theorem growthProfile_initial :
    growthProfile D G H ⟨0,le_rfl,D.T_pos.le⟩=1 := by simp [growthProfile, ContinuousMap.coe_mk, mul_zero, H.initial_values]

theorem growthProfile_pos (hhorizon : G.time G.H=G.t₀+D.T)
    t : 0 < growthProfile D G H t := by grind [growthProfile_eq_physical, H.physical_profile_positive]

def growthConstant : ℝ := 560*G.Θ^10/G.ε

theorem physicalGrowth_of_geometry
    (hinterval : G.S=Icc G.t₀ (G.t₀+D.T))
    (hhorizon : G.time G.H=G.t₀+D.T)
    (hstrain : ∀ (x : {x : Space // x ∈ Ω}) (t : Icc (0 : ℝ) D.T),
      G.M x (G.t₀+t)=D.M.field t x.1)
    (hnormal : ∀ (x : {x : Space // x ∈ Ω}) (t : Icc (0 : ℝ) D.T),
      G.r x (G.t₀+t)=D.normal.field t x.1) :
    PhysicalGrowth D Ω (growthProfile D G H) (growthConstant G) := by
  intro x hx w hw hw0 t s hst
  let ξ : {x : Space // x ∈ Ω} := ⟨x,hx⟩
  let u : ℝ → Space := fun r => w (r-G.t₀)
  have hA : MapsTo (·-G.t₀) G.S (Icc (0 : ℝ) D.T) := by
    intro r hr
    simp only [hinterval] at hr
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hB (r : Icc (0 : ℝ) D.T) : G.t₀+r ∈ Icc G.t₀ (G.time G.H) := by grind
  have hb := H.tangent_propagator ξ u (show ∀ r ∈ G.S, HasDerivWithinAt u
      (-(G.M ξ r) (u r)+(2*⟪G.r ξ r,(G.M ξ r) (u r)⟫_ℝ/‖G.r ξ r‖^2) • G.r ξ r) G.S r by
      intro r hr
      let sr : Icc (0 : ℝ) D.T := ⟨r-G.t₀,hA hr⟩
      have he : G.t₀+(sr : ℝ)=r := by dsimp [sr]; ring
      have hm : G.r ξ r=D.normal.field sr x := by rw [← he]; exact hnormal ξ sr
      rw [(show G.M ξ r=D.M.field sr x by rw [← he]; exact hstrain ξ sr),hm]
      simpa [one_smul,Function.comp_def,id_eq,physicalRhs,u] using ((hw sr).scomp r ((hasDerivAt_id r).sub_const G.t₀).hasDerivWithinAt hA)) (show ⟪G.r ξ G.t₀,u G.t₀⟫_ℝ=0 by
      have hm := hnormal ξ ⟨0,le_rfl,D.T_pos.le⟩
      simp [add_zero] at hm
      rw [hm]
      simpa [u,sub_self] using hw0) (G.t₀+s) (G.t₀+t) (hB s) (hB t)
    (add_le_add le_rfl (show (s : ℝ) ≤ t from hst))
  rw [← growthProfile_eq_physical D G H t,← growthProfile_eq_physical D G H s] at hb
  calc
    ‖w t‖ ≤ growthConstant G*(growthProfile D G H t/growthProfile D G H s)*‖w s‖ := by
      simpa [growthConstant,u,add_sub_cancel_left] using hb
    _ = growthConstant G*growthProfile D G H t/growthProfile D G H s*‖w s‖ := by ring

end EulerPacketGeometrySourceGrowth
