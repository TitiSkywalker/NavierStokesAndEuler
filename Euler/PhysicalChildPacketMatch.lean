module

public import Euler.ExactLiftedJointDifferentiability
public import Euler.PacketLiftedCoefficient
public import Euler.PhysicalChildVelocity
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

/-! The child particle velocity matches the physical reconstruction of
the actual common correction, including the source spatial scaling. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace EulerGraphInvariantFlow
  EulerAllOrderCorrectionData EulerAllOrderDriftCorrection EulerGraphPressurePotential
  EulerMetricTransport EulerPacketPhysicalTransform

variable (A : Parent)
  {P : ℝ} [Fact (0 < P)] {C : Data P A.T}
  (B : Budget P A.T_pos C)

def correctedPacketVelocity (k : ℝ) (Y u : Icc (0 : ℝ) A.T → Space → Space)
    (t : Icc (0 : ℝ) A.T) (x : Space) : Space :=
  u t x + A.ell • (C.κ • A.frame.field t (A.ell⁻¹ • Y t x)
    ((B.correctedFieldTower P).pointField t (cylinderGraph P k C.direction (A.ell⁻¹ • Y t x))))

def packetInverse (Y : Icc (0 : ℝ) A.T → Space → Space) (q : ℝ × Space) : Space :=
  A.ell⁻¹ • Y (projIcc 0 A.T A.T_pos.le q.1) (A.ell • q.2)

theorem correctedPacketVelocity_eq_physical k
    Y u t x :
    A.correctedPacketVelocity B k Y u t x =
      u t x + A.ell • physicalVelocity C.κ k C.direction
        (fun q => A.frame.realField A.T A.T_pos.le q.1 q.2)
        ((B.correctedFieldTower P).rawField A.T_pos.le) (A.packetInverse Y) (t,A.ell⁻¹ • x) := by
  simp [correctedPacketVelocity,physicalVelocity,
    inverseCoordinates,EulerPacketPhysicalTransform.graphVelocity,
    spaceTimeGraph_apply,packetInverse,FieldTower.rawField,SmoothTimeField.realField_apply,
    projIcc_of_mem A.T_pos.le t.property,(show A.ell • (A.ell⁻¹ • x)=x by rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]),cylinderGraph,coveringMap]

variable {raw : EulerPacketProfileRecursion.VectorField}
  (V : EulerPacketCylinderField.Field P A.T raw)
  (hV : C.approximation=V.toFieldTower)
  (G : EulerPhysicalGraphFlowBounds.Data P A.T)
  (hG : G.A=B.liftedPacketCoefficient P V)

include hV hG in
theorem graphPushforwardVelocity_corrected k
    Y u t x :
    A.graphPushforwardVelocity G k C.direction Y u t x = A.correctedPacketVelocity B k Y u t x := by
  simpa only [correctedPacketVelocity,graphLinear_apply,cylinderGraph,coveringMap] using (A.graphPushforwardVelocity_packet G k C.direction Y u C.κ
      (fun s q => (B.correctedFieldTower P).pointField s (coveringMap P q))
      (by
        intro s q
        rw [hG]
        exact B.liftedPacketCoefficient_eq_corrected P V hV s q) t x)

include hV hG in
theorem child_velocity_corrected k
    hgraph
    nextEll hnext hnext1
    Y u
    (hYX : ∀ t x, Y t (A.position t x)=x)
    (hvelocity : ∀ t x, A.velocity.field t x=u t (A.position t x))
    (t : Icc (0 : ℝ) A.T) x :
    (A.child G k C.direction hgraph nextEll hnext hnext1).velocity.field t x =
      A.correctedPacketVelocity B k Y u t
        ((A.child G k C.direction hgraph nextEll hnext hnext1).position t x) :=
  (A.child_velocity_pushforward G k C.direction hgraph nextEll hnext hnext1 Y u hYX hvelocity t x).trans
    (A.graphPushforwardVelocity_corrected B V hV G hG k Y u t _)

end EulerParentPacketFrames.Parent
