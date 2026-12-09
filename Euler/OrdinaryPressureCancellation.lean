module

public import Euler.OrdinaryL2Integration
public import Euler.MeanClassicalConstraints
public import Euler.MeanOrbitSmoothL2Field
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! A genuine smooth L² gradient belongs to the closed ordinary gradient
space, even when its scalar potential is not square-integrable. The
solenoidal remainder is both curl-free and harmonic, hence zero by the
actual L² integration-by-parts identity. -/

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanVectorIdentities
  EulerMeanSolenoidal EulerMeanSmoothRepresentative EulerMeanPressure EulerMeanClassical
  EulerMeanCutoffCurl EulerVectorCalculus Laplacian
open scoped ContDiff ENNReal

theorem solenoidal_orbit (A : SmoothL2Field Space) :
    SmoothOrbit (solenoidalProjection A.toLp) := by
  change ContDiff ℝ ∞ _
  rw [(funext (solenoidalProjection_translation · A.toLp) : (fun a => EulerMeanSolenoidal.translation a (solenoidalProjection A.toLp))=
      solenoidalProjection ∘ (fun a => EulerMeanSolenoidal.translation a A.toLp))]
  exact solenoidalProjection.contDiff.comp A.translation_contDiff

theorem gradient_mem (A : SmoothL2Field Space) (p : Space → ℝ)
    (hp : ContDiff ℝ ∞ p) (hgrad : ∀ x, A.field x=gradient p x) :
    A.toLp ∈ gradientSpace := by
  apply (fun A
      (hA : ∀ x i j, (fderiv ℝ A.field x (EuclideanSpace.single i 1)) j=
        (fderiv ℝ A.field x (EuclideanSpace.single j 1)) i) ↦ show A.toLp ∈ gradientSpace by
      let B := smoothL2Field (solenoidalProjection A.toLp) (solenoidal_orbit A)
      have hB : B.toLp=solenoidalProjection A.toLp := smoothL2Field_toLp _ _
      have hC : (solenoidalProjection A.toLp : Space → Space)=ᵐ[volume] B.field := by
        rw [← hB]
        exact B.toLp_ae
      apply (solenoidalProjection_eq_zero_iff A.toLp).1
      rw [← hB]
      apply Lp.ext
      filter_upwards [B.toLp_ae,Lp.coeFn_zero Space 2 (volume : Measure Space)] with x hb hD
      rw [hb,(field_zero_of_laplacian_zero B (show ∀ x, Δ B.field x=0 by
          intro x
          have h := congrFun (vectorCurl_vectorCurl B.field B.smooth) x
          rw [((fun A
              (hA : ∀ x i j, (fderiv ℝ A.field x (EuclideanSpace.single i 1)) j=
                (fderiv ℝ A.field x (EuclideanSpace.single j 1)) i) ↦ show vectorCurl A.field=0 by
              funext x
              ext i
              change partialDerivative (A.field · (i+2)) (i+1) x-
                partialDerivative (A.field · (i+1)) (i+2) x=0
              simp only [partialDerivative,fderiv_coordinate A.field x
                (A.smooth.differentiable (by simp) x)]
              exact sub_eq_zero.2 (hA x (i+1) (i+2))) B (show ∀ x i j, (fderiv ℝ B.field x (EuclideanSpace.single i 1)) j=
          (fderiv ℝ B.field x (EuclideanSpace.single j 1)) i by
                  intro x i j
                  have hd := (gradientSpace_classical_curl_zero _ (sub_solenoidalProjection_mem_gradient A.toLp)
                      (A.field-B.field) (show ((A.toLp-solenoidalProjection A.toLp : L2) : Space → Space)=ᵐ[volume] A.field-B.field by
                          filter_upwards [Lp.coeFn_sub A.toLp (solenoidalProjection A.toLp),A.toLp_ae,hC]
                            with x hs ha hb
                          simp only [hs,ha,hb,Pi.sub_apply]) (A.smooth.sub B.smooth)) x i j
                  rw [fderiv_sub (A.smooth.differentiable (by simp) x) (B.smooth.differentiable (by simp) x)] at hd
                  simp only [sub_apply,PiLp.sub_apply] at hd
                  linarith [hA x i j])),(funext
              (solenoidal_representative_divergence _ (solenoidalProjection_mem A.toLp) B.field B.smooth hC) : divergence B.field=0)] at h
          simp only [(show vectorCurl (0 : Space → Space) x=0 by
              ext i
              simp [vectorCurl,partialDerivative]),(show gradient (0 : Space → ℝ) x=0 by simp [gradient]),Pi.sub_apply,zero_sub] at h
          exact neg_eq_zero.1 h.symm)),Pi.zero_apply,hD]
      rfl) A
  intro x i j
  have h := partialDerivative_comm p (hp.of_le (by simp)) j i x
  rw [← (funext (fun y => by rw [hgrad,gradient_coordinate]) : (A.field · i)=partialDerivative p i),← (funext (fun y => by rw [hgrad,gradient_coordinate]) : (A.field · j)=partialDerivative p j)] at h
  simpa only [partialDerivative,fderiv_coordinate A.field x
    (A.smooth.differentiable (by simp) x)] using h

theorem potential_smooth (A : SmoothL2Field Space) (p : Space → ℝ)
    (hp : Differentiable ℝ p) (hgrad : ∀ x, A.field x=gradient p x) :
    ContDiff ℝ ∞ p := by
  apply contDiff_infty_iff_fderiv.2
  refine ⟨hp,?_⟩
  rw [(show fderiv ℝ p=(toDual ℝ Space) ∘ A.field by
      funext x
      rw [Function.comp_apply,hgrad,toDual_gradient])]
  exact (toDual ℝ Space).contDiff.comp A.smooth

end EulerOrdinarySobolev
