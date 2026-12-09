module

public import Euler.PacketSourceProfiles
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
open EulerTransversePacketProvider

@[expose] public section

/-! Literal slice and scalar-pressure regularity of the actually generated source profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

theorem Field.sliceDifferentiable {P T} [Fact (0 < P)] {raw raw_t}
    (G : Field P T raw) (H : Field P T raw_t) hT (hd : TimeDerivative hT G H)
    (t : Icc (0 : ℝ) T) x θ :
    SliceDifferentiable (Icc (0 : ℝ) T) raw (t,(x,θ)) :=
  ⟨(G.raw_hasDerivWithinAt hT H hd t x θ).differentiableWithinAt,
    (G.raw_smooth t).differentiable (by simp) (x,θ)⟩

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hT : M.T = D.T)
  (I Iprimary : InitialData P D)

include hT in
theorem source_high_slice p (t : Icc (0 : ℝ) M.T) x θ :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles P M D I Iprimary p).high (t,(x,θ)) := by
  let W := sourceProfileWitness P M D hT I Iprimary p
  exact W.high.sliceDifferentiable W.highDerivative M.T_pos.le W.high_time t x θ

include hT in
theorem source_mean_slice p (t : Icc (0 : ℝ) M.T) x θ :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles P M D I Iprimary p).mean (t,(x,θ)) := by
  let W := sourceProfileWitness P M D hT I Iprimary p
  exact W.mean.sliceDifferentiable W.meanDerivative M.T_pos.le W.mean_time t x θ

include hT in
theorem source_corrector_slice p (t : Icc (0 : ℝ) M.T) x θ :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles P M D I Iprimary p).corrector (t,(x,θ)) := by
  let W := sourceProfileWitness P M D hT I Iprimary p
  exact W.corrector.sliceDifferentiable W.correctorDerivative M.T_pos.le W.corrector_time t x θ

attribute [local simp] sourceProfiles

attribute [local simp] profiles_zero

include hT in
theorem source_highPressure_smooth p t :
    ContDiff ℝ ∞ (fun y => (sourceProfiles P M D I Iprimary p).highPressure (t,y)) := by
  by_cases hp0 : p = 0
  · simp_all [contDiff_const]
  by_cases hp1 : p = 1
  · subst p
    simpa [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile] using
      (homogeneousForcing (P := P) D).scalar_spatial_smooth Iprimary t
  have hp : 2 ≤ p := by omega
  let h : Nonempty (Forcing P D
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_highForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change ContDiff ℝ ∞ (fun y =>
    (highSolve P D I
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).2 (t,y))
  rw [highSolve_of_admissible D I _ h]
  exact (Classical.choice h).scalar_spatial_smooth I t

include hT in
theorem source_meanPressure_smooth p t :
    ContDiff ℝ ∞ (fun y => (sourceProfiles P M D I Iprimary p).meanPressure (t,y)) := by
  by_cases hp0 : p = 0
  · simp_all [contDiff_const]
  by_cases hp1 : p = 1
  · subst p
    simp [sourceProfiles,profiles_one,homogeneousPrimary]
    change ContDiff ℝ ∞ (fun _ => (0 : ℝ))
    exact contDiff_const
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_meanForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change ContDiff ℝ ∞ (fun y =>
    (EulerMeanPacketProvider.meanSolve M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).2 (t,y))
  rw [EulerMeanPacketProvider.meanSolve_of_admissible M _ h]
  exact (Classical.choice h).scalar_spatial_smooth t

include hT in
theorem source_meanPressure_angle p t x θ :
    (pressureJet (sourceProfiles P M D I Iprimary p).meanPressure (t,(x,θ))).2 angleDirection = 0 := by
  by_cases hp0 : p = 0
  · simp_all [pressureJet_zero]
  by_cases hp1 : p = 1
  · simp_all [profiles_one, homogeneousPrimary, primaryProfile, pressureJet_zero]
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_meanForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change (pressureJet (EulerMeanPacketProvider.meanSolve M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).2
        (t,(x,θ))).2 angleDirection = 0
  rw [EulerMeanPacketProvider.meanSolve_of_admissible M _ h]
  exact (Classical.choice h).scalar_angle_jet t x θ

include hT in
theorem source_high_tangent p t x θ :
    inner ℝ (D.normalField (t,(x,θ))) ((sourceProfiles P M D I Iprimary p).high (t,(x,θ))) = 0 := by
  by_cases hp0 : p = 0
  · simp_all [inner_zero_right]
  by_cases hp1 : p = 1
  · subst p
    simpa [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile] using
      (homogeneousForcing (P := P) D).vector_tangent Iprimary t x θ
  have hp : 2 ≤ p := by omega
  let h : Nonempty (Forcing P D
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_highForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change inner ℝ (D.normalField (t,(x,θ)))
    ((highSolve P D I
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).1 (t,(x,θ))) = 0
  rw [highSolve_of_admissible D I _ h]
  exact (Classical.choice h).vector_tangent I t x θ

end EulerPacketCylinderField
