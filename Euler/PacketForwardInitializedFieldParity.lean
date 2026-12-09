module

public import Euler.PacketFieldParityAlgebra
public import Euler.PacketForwardInitializedProfilesParity
public import Euler.PacketForwardInitializedCorrectionData
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! The literal zero-history initialized packet and its exact residual tail are odd
as actual cylinder L² paths, before and after coordinate normalization. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketPointJets
  EulerCylinderFieldReflection

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (eM : EulerMeanPacketProvider.EvenData M)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)

include hTime eM hSym hF hDM

theorem forwardInitializedVelocity_odd N κ :
    JointOdd M.T (fieldSum (N+1) κ
      (assembledVelocity N (forwardInitializedProfiles M D δ hδ ξ hs α))) :=
  ProfileParity.velocity_odd
    (fun i _ => forwardInitializedProfiles_parity M D hTime δ hδ ξ hs α
      eM hSym hF hDM i) κ

theorem forwardInitializedPacketField_odd N κ :
    (forwardInitializedPacketField M D hTime δ hδ ξ hs α N κ).ReflectionOdd := by
  apply Field.reflectionOdd_of_raw
  exact (forwardInitializedVelocity_odd M D hTime δ hδ ξ hs α
    eM hSym hF hDM N κ).matrix_apply _
    (sourceCoefficientEven period M D (InitialData.zero period D) hF hDM).inverse

theorem forwardInitializedNormalizedField_odd N k :
    (forwardInitializedNormalizedField M D hTime δ hδ ξ hs α N k).ReflectionOdd :=
  ((forwardInitializedPacketField_odd M D hTime δ hδ ξ hs α
    eM hSym hF hDM N k⁻¹).smul k).changeTime hTime

theorem forwardInitializedResidualField_odd Cagree
    N hN κ hκ :
    (forwardInitializedResidualField M D hTime δ hδ ξ hs α Cagree N hN κ hκ).ReflectionOdd := by
  let a := forwardInitializedProfiles M D δ hδ ξ hs α
  let G := fun i (_ : i ≤ N) =>
    forwardInitializedProfileWitness M D hTime δ hδ ξ hs α i
  have ha : a 0 = 0 := profiles_zero _ _
  intro t
  exact (ProfileRegularity.tailSumField M.T_pos G
    (sourceCoefficientData period M D (InitialData.zero period D) hTime) ha κ).reflection_neg_of_raw_odd
    t ((ProfileRegularity.residualTail_odd M.T_pos G (fun i _ => forwardInitializedProfiles_parity M D hTime δ hδ ξ hs α
        eM hSym hF hDM i : ∀ i, i ≤ N → ProfileParity M.T (a i))
        (sourceCoefficientData period M D (InitialData.zero period D) hTime)
        (sourceCoefficientEven period M D (InitialData.zero period D) hF hDM) ha κ) t)

theorem forwardInitializedNormalizedResidualField_odd Cagree
    N hN k hk :
    (forwardInitializedNormalizedResidualField M D hTime δ hδ ξ hs α
      Cagree N hN k hk).ReflectionOdd := (((forwardInitializedResidualField_odd M D hTime δ hδ ξ hs α
      eM hSym hF hDM Cagree N hN k⁻¹ (inv_ne_zero (by linarith))).multiply (sourceCoefficientData period M D (InitialData.zero period D) hTime).inverse
    (sourceCoefficientEven period M D (InitialData.zero period D) hF hDM).inverse).smul k).changeTime hTime

end EulerPacketTerminalDatum
