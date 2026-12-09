module

public import Euler.PacketForwardInitializedCorrectionParity
public import Euler.PacketLiftedParity
public import Euler.ParentPacketJoinedInput
public import Euler.ParentPacketParity
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

/-! Actual odd parent fields supply the parity data for both initialized
packet branches. The resulting corrected coefficient, and hence the
actual next particle map, retain oddness without a new symmetry premise. -/

noncomputable section

namespace EulerParentPacketFrames.OddData

open Set EulerSmoothLimit EulerSpatialCutoffs EulerPacketTerminalDatum
  EulerPacketCylinderField EulerPacketProfileRecursion EulerCorrectionAssembly
  EulerTimeIntervalRestriction EulerGraphInvariantFlow EulerAllOrderCorrectionData
  EulerAllOrderDriftCorrection

variable {A : Parent} (O : OddData A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] EulerTransverseFrameCoordinates.referencePlane m)
  (S : Set Space) (hS : IsCompact S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ S) (α : ℝ)

include O hSym

theorem forwardCorrectionParity N hN k hk :
    ParityData period
      (forwardInitializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm R S hS H) N hN k hk) :=
  forwardInitializedCorrectionParityData (A.meanData H) (A.transverseData m hm R S hS) rfl
    δ hδ ξ hs α (O.meanEvenData H) hSym O.frame_even O.strain_even
    (A.sourceAgreement m hm R S hS H) N hN k hk

theorem joinedCorrectionParity τ hτ (hτT : τ < A.T)
    N hN k hk :
    ParityData period
      (initializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS) rfl
        τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT) δ hδ ξ hs α
        (A.sourceAgreement m hm R S hS H) N hN k hk) := by
  apply initializedCorrectionParityData (A.meanData H) (A.transverseData m hm R S hS) rfl
    τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT) δ hδ ξ hs α
    (O.meanEvenData H) hSym O.frame_even O.strain_even
    _ (A.sourceAgreement m hm R S hS H) N hN k hk
  intro t x
  exact O.curvature_even (initialInclusion A.T τ hτT.le t) x

omit hSym [CompleteSpace U] in
theorem childOfPacket {P} [Fact (0 < P)] {C}
    (B : Budget P A.T_pos C) (E : ParityData P C)
    {raw} (V : Field P A.T raw) (hV : C.approximation=V.toFieldTower)
    (G : EulerPhysicalGraphFlowBounds.Data P A.T) (hG : G.A=B.liftedPacketCoefficient P V)
    k hgraph
    nextEll hnext hnext1 :
    OddData (A.child G k C.direction hgraph nextEll hnext hnext1) := by
  apply O.child G _ k C.direction hgraph nextEll hnext hnext1
  intro t
  rw [hG]
  exact B.liftedPacketCoefficient_odd P V hV E t

end EulerParentPacketFrames.OddData
