module

public import Euler.EulerSpatialRescaling
public import Euler.ParentNormalizedGeometry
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
open EulerSpatialRescaling

@[expose] public section

/-! Normalizing the actual parent Euler velocity and pressure preserves
Euler and supplies the true time law of the normalized particle map. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set Filter EulerSmoothLimit EulerLagrangian
open scoped Topology

variable (A : Parent)

def normalizedVelocity (u : ℝ × Space → Space) : ℝ × Space → Space :=
  EulerSpatialRescaling.velocity A.ell⁻¹ u

def normalizedPressure (p : ℝ × Space → ℝ) : ℝ × Space → ℝ :=
  pressure A.ell⁻¹ p

@[simp] theorem normalizedVelocity_apply u q :
    A.normalizedVelocity u q=A.ell⁻¹ • u (q.1,A.ell • q.2) := by
  simp [normalizedVelocity,EulerSpatialRescaling.velocity,coordinates_apply,inv_inv]

@[simp] theorem normalizedPressure_apply p q :
    A.normalizedPressure p q=(A.ell⁻¹)^2*p (q.1,A.ell • q.2) := by
  simp [normalizedPressure,pressure,coordinates_apply,inv_inv]

theorem normalizedVelocity_differentiableAt u t x
    (hu : DifferentiableAt ℝ u (t,A.ell • x)) :
    DifferentiableAt ℝ (A.normalizedVelocity u) (t,x) := by
  apply (velocity_hasFDerivAt A.ell⁻¹ u (t,x) ?_).differentiableAt
  simpa [coordinates_apply,inv_inv] using hu

theorem normalizedPressure_differentiableAt p t x
    (hp : DifferentiableAt ℝ (fun y => p (t,y)) (A.ell • x)) :
    DifferentiableAt ℝ (fun y => A.normalizedPressure p (t,y)) x := by
  rw [(funext (fun y => A.normalizedPressure_apply p (t,y)) : (fun y => A.normalizedPressure p (t,y)) = (fun y => (A.ell⁻¹)^2*p (t,A.ell • y)))]
  exact (hp.comp x (A.ell • ContinuousLinearMap.id ℝ Space).differentiableAt : DifferentiableAt ℝ (fun y => p (t,A.ell • y)) x).const_mul ((A.ell⁻¹)^2)

theorem normalizedMomentum_zero u p
    t x
    (hu : DifferentiableAt ℝ u (t,A.ell • x))
    (hp : DifferentiableAt ℝ (fun y => p (t,y)) (A.ell • x))
    (he : momentumResidual u p (t,A.ell • x)=0) :
    momentumResidual (A.normalizedVelocity u) (A.normalizedPressure p) (t,x)=0 := by
  apply momentumResidual_zero A.ell⁻¹ (inv_ne_zero A.ell_pos.ne') u p (t,x)
  · simpa [coordinates_apply,inv_inv] using hu
  · simpa [inv_inv] using hp
  · simpa [coordinates_apply,inv_inv] using he

theorem packetPosition_velocity_eventually u
    (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x=u (t,A.position t x))
    t (ht : t ∈ Ioo 0 A.T) x :
    (fderiv ℝ A.packetPosition · (1,0)) =ᶠ[𝓝 (t,x)]
      fun q => A.normalizedVelocity u (q.1,A.packetPosition q) := by
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)] with q hq
  rw [A.packetPosition_time q.1 hq q.2,A.normalizedVelocity_apply]
  rw [(show A.ell • A.packetPosition q =
      A.position ⟨q.1,hq.1.le,hq.2.le⟩ (A.ell • q.2) by
      rw [A.packetPosition_apply ⟨q.1,hq.1.le,hq.2.le⟩ q.2,
        smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]),hvelocity]

theorem normalizedVelocity_add_restore (u w : ℝ × Space → Space) q :
    EulerSpatialRescaling.velocity A.ell (fun r => A.normalizedVelocity u r+w r) q =
      u q + A.ell • w (q.1,A.ell⁻¹ • q.2) := by
  change A.ell • (A.normalizedVelocity u (q.1,A.ell⁻¹ • q.2)+w (q.1,A.ell⁻¹ • q.2))=_
  rw [smul_add]
  change EulerSpatialRescaling.velocity A.ell (A.normalizedVelocity u) q+_=_
  rw [(fun u q ↦ show EulerSpatialRescaling.velocity A.ell (A.normalizedVelocity u) q=u q by
      simp [EulerSpatialRescaling.velocity,coordinates_apply,
        normalizedVelocity_apply,smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul])]

end EulerParentPacketFrames.Parent
