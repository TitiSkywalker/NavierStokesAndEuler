module

public import Euler.SmoothTimeFieldChain
public import Euler.ParentPacketPhysicalCoefficients
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude

@[expose] public section

/-! The actual parent strain obeys the matrix Riccati equation. Its
inverse derivative is derived from the polynomial cofactor construction
and the genuine frame identity, including the time-interval endpoints. -/

noncomputable section

namespace EulerParentPacketFrames

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketCofactor
  EulerVolterraConvolution
open scoped ContDiff BoundedContinuousFunction

namespace Parent

variable (G : Parent)

def inverseDerivative : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  (SmoothTimeField.bilinear (compL ℝ Space Space Space) G.inverse
    (SmoothTimeField.bilinear (compL ℝ Space Space Space) G.first G.inverse)).map
      (-ContinuousLinearMap.id ℝ EndSpace)

@[simp] theorem inverseDerivative_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.inverseDerivative.field t x =
      -((G.inverse.field t x).comp ((G.first.field t x).comp (G.inverse.field t x))) := rfl

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem inverse_time : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.inverse G.inverseDerivative := by
  let J := (SmoothTimeField.bilinear cofactorBilinear G.first G.frame).add
    (SmoothTimeField.bilinear cofactorBilinear G.frame G.first)
  have hJ : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.inverse J :=
    G.frame_time.bilinear cofactorBilinear G.frame_time
  apply hJ.congr_fields (fun _ _ => rfl)
  intro t x
  have hd := (hJ t x).clm_comp (G.frame_time t x)
  rw [(show (fun s => (G.inverse.realField G.T G.T_pos.le s x).comp
      (G.frame.realField G.T G.T_pos.le s x)) = fun _ => ContinuousLinearMap.id ℝ Space by
      funext s
      apply ContinuousLinearMap.ext
      intro v
      exact G.inverse_left (projIcc 0 G.T G.T_pos.le s) x v)] at hd
  simp only [SmoothTimeField.realField_apply] at hd
  rw [G.inverseDerivative_apply]
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : EndSpace => A (G.inverse.field t x v)) ((hd.derivWithin (uniqueDiffOn_Icc G.T_pos t t.property)).symm.trans
      ((hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) G.T)
        (ContinuousLinearMap.id ℝ Space)).derivWithin
          (uniqueDiffOn_Icc G.T_pos t t.property)) : (J.field t x).comp (G.frame.field t x)+
      (G.inverse.field t x).comp (G.first.field t x)=0)
  simp only [add_apply,comp_apply,G.inverse_right] at hv
  simpa only [neg_apply,comp_apply] using eq_neg_of_add_eq_zero_left hv

def strainDerivative : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  ((SmoothTimeField.bilinear (compL ℝ Space Space Space) G.strain G.strain).add G.curvature).map
    (-ContinuousLinearMap.id ℝ EndSpace)

@[simp] theorem strainDerivative_apply (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.strainDerivative.field t x =
      -(G.strain.field t x).comp (G.strain.field t x)-G.curvature.field t x := by
  change -((G.strain.field t x).comp (G.strain.field t x)+G.curvature.field t x)=_
  abel

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem strain_time : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.strain G.strainDerivative := by
  apply (G.first_time.bilinear (compL ℝ Space Space Space) G.inverse_time).congr_fields (fun _ _ => rfl)
  intro t x
  change (G.second.field t x).comp (G.inverse.field t x)+
    (G.first.field t x).comp (G.inverseDerivative.field t x)=G.strainDerivative.field t x
  rw [G.strainDerivative_apply,G.inverseDerivative_apply,G.strain_apply,G.curvature_apply]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,comp_apply,neg_apply,sub_apply,map_neg]
  abel

/-- The exact clamped-time form used by the source ray/velocity dynamics. -/
theorem strain_within (t : Icc (0 : ℝ) G.T) (x : Space) :
    HasDerivWithinAt (fun s => extendPath G.T G.T_pos.le G.strain.field s x)
      (-(G.strain.field t x).comp (G.strain.field t x)-G.curvature.field t x)
      (Icc (0 : ℝ) G.T) t := by
  simpa only [SmoothTimeField.realField,G.strainDerivative_apply] using G.strain_time t x

def centerStrain (t : ℝ) : EndSpace :=
  extendPath G.T G.T_pos.le G.strain.field t 0

def centerCurvature (t : ℝ) : EndSpace :=
  extendPath G.T G.T_pos.le G.curvature.field t 0

def centerStrainDerivative (t : ℝ) : EndSpace :=
  extendPath G.T G.T_pos.le G.strainDerivative.field t 0

theorem centerStrain_derivative (τ : ℝ) (hτ : 0 ≤ τ)
    (t : ℝ) (ht : t ∈ Icc τ G.T) :
    HasDerivWithinAt G.centerStrain (G.centerStrainDerivative t) (Icc τ G.T) t := by
  have ht0 : t ∈ Icc (0 : ℝ) G.T := ⟨hτ.trans ht.1,ht.2⟩
  unfold centerStrain centerStrainDerivative
  simpa only [SmoothTimeField.realField,extendPath,
    projIcc_of_mem G.T_pos.le ht0] using ((G.strain_time ⟨t,ht0⟩ 0).mono (show Icc τ G.T ⊆ Icc (0 : ℝ) G.T from fun _ hs => ⟨hτ.trans hs.1,hs.2⟩))

/-- The fixed-center derivative bound needed by the next geometric stage
follows from the actual strain/curvature bounds and one scalar guard. -/
theorem centerStrainDerivative_bound (τ CM CH K : ℝ) (hτ : 0 ≤ τ) (hCM : 0 ≤ CM)
    (hM : ∀ t ∈ Icc τ G.T, ‖G.centerStrain t‖ ≤ CM)
    (hH : ∀ t ∈ Icc τ G.T, ‖G.centerCurvature t‖ ≤ CH)
    (hK : CM^2+CH ≤ K^2) (t : ℝ) (ht : t ∈ Icc τ G.T) :
    ‖G.centerStrainDerivative t‖ ≤ K^2 := by
  have ht0 : t ∈ Icc (0 : ℝ) G.T := ⟨hτ.trans ht.1,ht.2⟩
  have hm := hM t ht
  have hh := hH t ht
  simp only [centerStrain,centerCurvature,extendPath,projIcc_of_mem G.T_pos.le ht0] at hm hh
  simpa only [centerStrainDerivative,extendPath,projIcc_of_mem G.T_pos.le ht0] using (((fun (CM CH : ℝ) (hCM : 0 ≤ CM)
      (t : Icc (0 : ℝ) G.T) (x : Space)
      (hM : ‖G.strain.field t x‖ ≤ CM) (hH : ‖G.curvature.field t x‖ ≤ CH) ↦ show ‖G.strainDerivative.field t x‖ ≤ CM^2+CH by
      apply ((show ‖G.strainDerivative.field t x‖ ≤ ‖G.strain.field t x‖^2+‖G.curvature.field t x‖ by
          rw [G.strainDerivative_apply]
          calc
            _ ≤ ‖-(G.strain.field t x).comp (G.strain.field t x)‖+‖G.curvature.field t x‖ :=
              norm_sub_le _ _
            _ ≤ _ := by
              rw [norm_neg,pow_two]
              exact add_le_add (opNorm_comp_le _ _) le_rfl)).trans
      simpa only [pow_two] using add_le_add (mul_le_mul hM hM (norm_nonneg _) hCM) hH) CM CH hCM ⟨t,ht0⟩ 0 hm hh).trans hK)

section Transverse

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] EulerTransverseFrameCoordinates.referencePlane m)
  (S : Set Space) (hS : IsCompact S)

end Transverse

end Parent
end EulerParentPacketFrames
