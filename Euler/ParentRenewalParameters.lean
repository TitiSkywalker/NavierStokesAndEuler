module

public import Euler.PacketGeometryAssembly
public import Euler.ParentPacketGeometryGuards
public import Euler.ParentStateGeometry
public import Euler.GraphDivergence
public import Euler.PacketExactEulerianField
public import Euler.PacketExactPhysicalDivergence
public import Euler.PacketExactSourceEquation
public import Euler.PacketForwardInitializedProfilesParity
public import Euler.PacketLiftedParity
public import Euler.ParentEulerEndpoints
public import Euler.ParentEulerParity
public import Euler.SmoothFlowParity
public import Euler.SmoothL2ScalingContinuity
public import Euler.SmoothTimeFieldParity
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Quantitative parameters at a genuine geometric target. The matching
certificate below is proved for the actual state renewal constructors in
`ParentTargetRenewal`; it records equality of the physical matrix and the
two physical vectors, rather than postulating their scalar estimates. -/

noncomputable section

namespace EulerPacketMovingFrame.PhysicalGeometryData

open Set InnerProductSpace EulerSmoothLimit

variable {ι : Type*} (G : PhysicalGeometryData ι)

def couplingError : ℝ := G.y^4+G.σ^2*G.y^2+8*G.σ*G.y^3+
  30000000*neighborStabilityConstant*G.error*G.Θ^40

def tiltError : ℝ := 1500*G.σ+30000000*neighborStabilityConstant*G.error*G.Θ^40

/-- A lower bound for the magnitude of the leading compressive term. -/
def compressionScale : ℝ := G.a/(20*G.ε*G.target)

theorem nextCoupling_error : |G.nextCoupling/G.a-1| ≤ G.couplingError := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  exact J.next_frame.1

theorem nextTilt_error : |(G.y⁻¹)^2*G.nextTilt-1| ≤ G.tiltError := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  exact J.next_frame.2

theorem nextTilt_pos (herror : G.tiltError ≤ 1/2) : 0 < G.nextTilt := by
  have h := (abs_le.mp G.nextTilt_error).1
  have hn : 0 < (G.y⁻¹)^2 := sq_pos_of_pos (inv_pos.mpr G.y_pos)
  by_contra hneg
  have hzero := mul_nonpos_of_nonneg_of_nonpos hn.le (le_of_not_gt hneg)
  linarith only [h,herror,hzero]

/-- The existing geometric smallness guard leaves enough compression
margin for any subsequent center remainder of size at most one. -/
theorem compression_margin {e : ℝ} (he : e ≤ 1) :
    3*(G.G+G.d)+e < G.compressionScale := by
  have hbound := G.error_le_one
  have hn : 0 ≤ G.ε*G.Θ*G.G^2 := by positivity [G.epsilon_pos,G.Theta_pos]
  have hd : G.d ≤ 1/16 := by
    unfold error at hbound
    linarith only [hbound,hn]
  have hsmall : G.ε*G.Θ*G.G^2 ≤ 1/256 := by
    unfold error at hbound
    linarith only [hbound,G.d_nonneg]
  have hg : 3*(G.G+G.d)+1 ≤ 5*G.G^2 := by
    linarith only [hd,G.G_lower,sq_nonneg (G.G-1)]
  have hprod := mul_le_mul_of_nonneg_right hg
    (mul_nonneg G.epsilon_pos.le G.Theta_pos.le)
  have htime := mul_le_mul_of_nonneg_left G.target_le_Theta G.epsilon_pos.le
  have hnorm : 0 ≤ 3*(G.G+G.d)+1 := by positivity [G.G_lower,G.d_nonneg]
  have htarget := mul_le_mul_of_nonneg_left htime hnorm
  have hstrong : 3*(G.G+G.d)+1 < G.compressionScale := by
    unfold compressionScale
    apply (lt_div_iff₀ (show 0 < 20*G.ε*G.target by positivity [G.epsilon_pos,G.target_pos])).mpr
    linarith only [hprod,htarget,hsmall,G.a_lower]
  linarith only [he,hstrong]

theorem nextCompression_le : G.nextCompression ≤ -G.compressionScale+3*(G.G+G.d) := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  have hm := mul_le_mul_of_nonneg_right G.target_shear_lower G.epsilon_pos.le
  have hd := div_le_div_of_nonneg_right hm
    (show 0 ≤ 10*G.target by positivity [G.target_pos])
  have he : (G.a/(2*G.ε^2)*G.ε)/(10*G.target)=G.compressionScale := by
    unfold compressionScale
    field_simp [G.epsilon_pos.ne',G.target_pos.ne']
    ring
  rw [he] at hd
  have hb := J.compression_bound
  rw [neg_div] at hb
  linarith only [hb,hd]

theorem target_shear_normalization (hδ : 0 < G.δ) :
    (G.amplitude/G.δ)*G.targetSize=G.hchild := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  calc
    _ = (G.amplitude*G.targetSize)/G.δ := by ring
    _ = (G.δ*G.hchild)/G.δ := by rw [J.amplitude_normalization]
    _ = G.hchild := by field_simp

end EulerPacketMovingFrame.PhysicalGeometryData

namespace EulerParentPacketFrames

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketSourceGeometry
  EulerTransversePacketProvider

variable {ι : Type*} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {D : Data V} (G : PhysicalGeometryData ι) (P : ParentFrame D G.targetTime)

/-- Exact target matching, supplied by the actual forward or joined
`SmoothState` renewal. In particular the primary is not renormalized. -/
structure RenewalAtTarget : Prop where
  matrix_eq : P.B G.targetTime=G.M G.center G.targetTime
  ray_eq : P.m G.targetTime=G.r G.center G.targetTime
  velocity_eq : P.v G.targetTime=G.w G.center G.targetTime
  coefficient_eq : P.c=G.amplitude/G.δ

namespace RenewalAtTarget

variable {G P} (J : RenewalAtTarget G P)

include J

theorem a_eq : P.a=G.nextCoupling := by
  simp only [ParentFrame.a,PhysicalGeometryData.nextCoupling,
    J.matrix_eq,J.ray_eq,J.velocity_eq]

theorem sigma_eq : P.sigma=Real.sqrt G.nextTilt := by
  simp only [ParentFrame.sigma,PhysicalGeometryData.nextTilt,
    J.matrix_eq,J.ray_eq,J.velocity_eq]

theorem shear_eq (hδ : 0 < G.δ) : P.shear=G.hchild := by
  change P.c*(‖P.m G.targetTime‖*‖P.v G.targetTime‖)=G.hchild
  rw [J.coefficient_eq,J.ray_eq,J.velocity_eq]
  exact G.target_shear_normalization hδ

theorem coupling_error : |P.a/G.a-1| ≤ G.couplingError := by
  rw [J.a_eq]
  exact G.nextCoupling_error

theorem sigma_sq (herror : G.tiltError ≤ 1/2) : P.sigma^2=G.nextTilt := by
  rw [J.sigma_eq,Real.sq_sqrt (G.nextTilt_pos herror).le]

theorem tilt_error (herror : G.tiltError ≤ 1/2) :
    |(G.y⁻¹)^2*P.sigma^2-1| ≤ G.tiltError := by
  rw [J.sigma_sq herror]
  exact G.nextTilt_error

theorem tilt_interval (herror : G.tiltError ≤ 1/2) :
    1/2 ≤ (G.y⁻¹)^2*P.sigma^2 ∧ (G.y⁻¹)^2*P.sigma^2 ≤ 3/2 := by
  have h := abs_le.mp (J.tilt_error herror)
  constructor <;> linarith only [h.1,h.2,herror]

theorem background_compression_eq :
    ⟪P.B G.targetTime (unit (P.m G.targetTime)),unit (P.m G.targetTime)⟫_ℝ=
      G.nextCompression := by
  rw [J.matrix_eq,J.ray_eq]
  exact real_inner_comm _ _

end RenewalAtTarget
end EulerParentPacketFrames
