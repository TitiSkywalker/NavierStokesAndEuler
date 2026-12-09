module

public import Euler.PacketPhysicalEulerTransform
public import Euler.ParentPacketPhysicalCoefficients
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open SmoothTimeField

@[expose] public section

/-! A true particle velocity law and the actual Euler equation determine
the particle acceleration. Continuity extends the identity to both
endpoints; no acceleration or pressure-force match is assumed. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set Filter EulerSmoothLimit
open scoped Topology

variable (A : Parent)

def realPosition (t : ℝ) (x : Space) : Space :=
  x+A.displacement.realField A.T A.T_pos.le t x

@[simp] theorem realPosition_apply (t : Icc (0 : ℝ) A.T) x :
    A.realPosition t x=A.position t x := by simp [realPosition, realField_apply, position]

theorem acceleration_physical_of_euler
    u p
    force
    (hforce : Continuous (Function.uncurry force))
    (hgradient : ∀ (t : Icc (0 : ℝ) A.T) x, gradient (fun y => p (t,y)) x=force t x)
    (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x=u (t,A.position t x))
    (hdiff : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ u (t,x))
    (heuler : ∀ t ∈ Ioo 0 A.T, ∀ x, EulerLagrangian.momentumResidual u p (t,x)=0)
    t x :
    A.acceleration.field t x= -force t (A.position t x) := by
  let f : ℝ → Space := fun s => A.acceleration.realField A.T A.T_pos.le s x
  let g : ℝ → Space := fun s => -force (projIcc 0 A.T A.T_pos.le s) (A.realPosition s x)
  simpa [f,g,realField_apply,A.realPosition_apply,
    projIcc_of_mem A.T_pos.le t.property] using ((show EqOn f g (Ioo 0 A.T) by
        intro s hs
        have hh := (fun (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T) ↦ show A.acceleration.field t x= -gradient (fun y => p (t,y)) (A.position t x) by
            have position_time :
             HasDerivWithinAt (A.realPosition · x) (A.velocity.field t x) (Icc (0 : ℝ) A.T) t := (A.displacement_time t x).const_add x
            have hc := (show HasFDerivAt u (fderiv ℝ u (t,A.position t x)) (id (t : ℝ),A.realPosition t x) by simpa [id_eq,A.realPosition_apply] using (hdiff t ht (A.position t x)).hasFDerivAt).comp_hasDerivAt (t : ℝ) ((hasDerivAt_id (t : ℝ)).prodMk ((position_time).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
            have hc' : HasDerivAt (fun s => u (s,A.realPosition s x))
                (fderiv ℝ u (t,A.position t x) (1,A.velocity.field t x)) t := by
              simpa [Function.comp_def,id_eq,A.realPosition_apply] using hc
            have hh := heuler t ht (A.position t x)
            change fderiv ℝ u (t,A.position t x) (1,u (t,A.position t x)) +
              gradient (fun y => p (t,y)) (A.position t x)=0 at hh
            rw [← hvelocity t x,← ((((A.velocity_time t x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq (show (fun s => u (s,A.realPosition s x)) =ᶠ[𝓝 (t : ℝ)]
                (A.velocity.realField A.T A.T_pos.le · x) by
                filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
                simpa [realPosition,realField,EulerVolterraConvolution.extendPath,
                  projIcc_of_mem A.T_pos.le ⟨hs.1.le,hs.2.le⟩,position] using (hvelocity ⟨s,hs.1.le,hs.2.le⟩ x).symm)).unique hc')] at hh
            exact eq_neg_of_add_eq_zero_left hh) ⟨s,hs.1.le,hs.2.le⟩ hs
        rw [hgradient] at hh
        simpa [f,g,realPosition,realField,EulerVolterraConvolution.extendPath,
          projIcc_of_mem A.T_pos.le ⟨hs.1.le,hs.2.le⟩,position] using hh).closure ((A.acceleration.realField_joint_continuous A.T A.T_pos.le).comp
        (continuous_id.prodMk continuous_const) : Continuous f) ((hforce.comp ((show Continuous (projIcc 0 A.T A.T_pos.le) from continuous_projIcc).prodMk
        ((continuous_snd.add (A.displacement.realField_joint_continuous A.T A.T_pos.le) : Continuous (Function.uncurry A.realPosition)).comp (continuous_id.prodMk continuous_const)))).neg : Continuous g) (show (t : ℝ) ∈ closure (Ioo (0 : ℝ) A.T) by
        rw [closure_Ioo A.T_pos.ne]
        exact t.property))

end EulerParentPacketFrames.Parent
