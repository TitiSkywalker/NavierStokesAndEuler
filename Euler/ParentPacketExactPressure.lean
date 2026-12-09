module

public import Euler.ParentPacketExactEuler
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Meta
public import Init.Meta.Defs
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Function

@[expose] public section

/-! The actual scalar pressure of the corrected source packet has the
constructed continuous physical pressure force, at every time. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerTransverseFrameCoordinates
  EulerAllOrderCorrectionData EulerAllOrderDriftCorrection EulerPacketCorrectionCoefficients
  EulerPacketPhysicalTransform EulerLagrangian
open scoped ContDiff

local instance instNormedAddCommGroupSpace_ParentPacketExactPressure : NormedAddCommGroup Space := inferInstance
local instance instNormedSpaceRealSpace_ParentPacketExactPressure : NormedSpace ℝ Space := inferInstance
local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance

variable (A : Parent)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : Space) (hm : ‖m‖=1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set Space) (hSupport : IsCompact support)


variable {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1}
  {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))


def exactPacketForce (k : ℝ) (Y force : Icc (0 : ℝ) A.T → Space → Space)
    (t : Icc (0 : ℝ) A.T) (x : Space) : Space :=
  force t x + A.ell • (A.inverse.field t (A.ell⁻¹ • Y t x)).adjoint
    (((exactPacketOfResidual P B residual)).graphPressure k t (A.ell⁻¹ • Y t x))

theorem exactPacketForce_continuous k Y force
    (hY : Continuous (uncurry Y)) (hforce : Continuous (uncurry force)) :
    Continuous (uncurry (A.exactPacketForce m hm J support hSupport B residual k Y force)) := by
  exact (fun (Y force g : Icc (0 : ℝ) A.T → Space → Space)
      (hY : Continuous (uncurry Y)) (hforce : Continuous (uncurry force))
      (hg : Continuous (uncurry g)) ↦ show Continuous (fun q : Icc (0 : ℝ) A.T × Space => force q.1 q.2 +
        A.ell • (A.inverse.field q.1 (A.ell⁻¹ • Y q.1 q.2)).adjoint
          (g q.1 (A.ell⁻¹ • Y q.1 q.2))) by
      let r : Icc (0 : ℝ) A.T × Space → Space := fun q => A.ell⁻¹ • Y q.1 q.2
      have hA : Continuous (fun q => (q.1,r q)) :=
        continuous_fst.prodMk (hY.const_smul A.ell⁻¹ : Continuous r)
      exact hforce.add (((((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).continuous : Continuous (fun L => L.adjoint)).comp (f := fun q : Icc (0 : ℝ) A.T × Space => A.inverse.field q.1 (r q)) ((show Continuous (fun q : Icc (0 : ℝ) A.T × Space => A.inverse.field q.1 q.2) by
          simpa [comp_def,uncurry_def,SmoothTimeField.realField_apply] using ((A.inverse.realField_joint_continuous A.T A.T_pos.le).comp
              ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd : Continuous (fun q : Icc (0 : ℝ) A.T × Space => ((q.1 : ℝ),q.2))))).comp (f := fun q : Icc (0 : ℝ) A.T × Space => (q.1,r q)) hA)).clm_apply (hg.comp (f := fun q : Icc (0 : ℝ) A.T × Space => (q.1,r q)) hA)).const_smul A.ell)) Y force
    ((exactPacketOfResidual P B residual).graphPressure k) hY hforce
    ((exactPacketOfResidual P B residual).graphPressure_joint_continuous k)

variable (k : ℝ) (hk : k*κ=1) (Y : Icc (0 : ℝ) A.T → Space → Space)
  (hXY : ∀ t x, A.position t (Y t x)=x) (hY : Continuous (uncurry Y))
  (p : ℝ × Space → ℝ) (force : Icc (0 : ℝ) A.T → Space → Space)
  (hp : ∀ (t : Icc (0 : ℝ) A.T) x, DifferentiableAt ℝ (fun y => p (t,y)) x)
  (hgradient : ∀ (t : Icc (0 : ℝ) A.T) x, gradient (fun y => p (t,y)) x=force t x)

include hk hXY hY hp hgradient in
theorem normalizedExactPressure_gradient (t : Icc (0 : ℝ) A.T) x :
    gradient (fun y => A.normalizedExactPressure m hm J support hSupport B residual k Y p (t,y)) x =
      A.ell⁻¹ • force t (A.ell • x) +
        (A.inverse.field t (A.packetInverse Y (t,x))).adjoint
          (((exactPacketOfResidual P B residual)).graphPressure k t (A.packetInverse Y (t,x))) := by
  have hn := EulerSpatialRescaling.pressure_gradient A.ell⁻¹ (inv_ne_zero A.ell_pos.ne') p (t,x)
    (by simpa [inv_inv] using hp t (A.ell • x))
  simp [inv_inv] at hn
  change gradient (fun y => A.normalizedPressure p (t,y)) x =
    A.ell⁻¹ • gradient (fun y => p (t,y)) (A.ell • x) at hn
  change gradient (fun y => A.normalizedPressure p (t,y)+
    physicalPressure (((exactPacketOfResidual P B residual)).rawGraphPotential k) (A.packetInverse Y) (t,y)) x=_
  erw [gradient_add _ _ x (A.normalizedPressure_differentiableAt p t x (hp t (A.ell • x)))
    ((exact_physicalPressure_smooth (A.transverseData m hm J support hSupport) (exactPacketOfResidual P B residual)
        (fun s y => A.packetPosition (s,y)) (fun s y => A.packetInverse Y (s,y))
        (fun s y => A.packetPosition_spatial s y)
        (fun s y => A.packetInverse_right Y hXY (s,y))
        (A.packetInverse_time_continuous Y hY) k hk (A.packetInverse Y) (fun _ _ => rfl) t).differentiable (by simp) x),hn,(exact_physicalPressure_gradient (A.transverseData m hm J support hSupport) (exactPacketOfResidual P B residual)
        (fun s y => A.packetPosition (s,y)) (fun s y => A.packetInverse Y (s,y))
        (fun s y => A.packetPosition_spatial s y)
        (fun s y => A.packetInverse_right Y hXY (s,y))
        (A.packetInverse_time_continuous Y hY) k hk (A.packetInverse Y) (fun _ _ => rfl) t x),hgradient]
  change A.ell⁻¹ • force t (A.ell • x) + κ •
    (A.inverse.field t (A.packetInverse Y (t,x))).adjoint
      (((exactPacketOfResidual P B residual)).pressure.pointField t (EulerGraphPressurePotential.cylinderGraph P k m (A.packetInverse Y (t,x)))) = _
  apply congrArg (A.ell⁻¹ • force t (A.ell • x) + ·)
  exact ((A.inverse.field t (A.packetInverse Y (t,x))).adjoint.map_smul κ
    ((exactPacketOfResidual P B residual).pressure.pointField t
      (EulerGraphPressurePotential.cylinderGraph P k m (A.packetInverse Y (t,x))))).symm

include hk hXY hY hp hgradient in
theorem exactPacketPressure_gradient (t : Icc (0 : ℝ) A.T) x :
    gradient (fun y => A.exactPacketPressure m hm J support hSupport B residual k Y p (t,y)) x =
      A.exactPacketForce m hm J support hSupport B residual k Y force t x := by
  change gradient (fun y => EulerSpatialRescaling.pressure A.ell
    (A.normalizedExactPressure m hm J support hSupport B residual k Y p) (t,y)) x=_
  rw [(EulerSpatialRescaling.pressure_gradient A.ell A.ell_pos.ne'
      (A.normalizedExactPressure m hm J support hSupport B residual k Y p) (t,x)
      (A.normalizedExactPressure_differentiableAt m hm J support hSupport B residual k hk Y hXY hY p hp t
        (A.ell⁻¹ • x))),A.normalizedExactPressure_gradient m hm J support hSupport B residual k hk Y hXY hY
    p force hp hgradient t (A.ell⁻¹ • x)]
  have hx : A.ell • (A.ell⁻¹ • x)=x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  rw [hx,(show A.packetInverse Y (t,A.ell⁻¹ • x)=A.ell⁻¹ • Y t x by simp [packetInverse,projIcc_of_mem A.T_pos.le t.property,hx]),smul_add,smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  rfl

end EulerParentPacketFrames.Parent
