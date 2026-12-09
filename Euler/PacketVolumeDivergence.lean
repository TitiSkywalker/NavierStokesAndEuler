module

public import Euler.PacketParentFlowDifferentiation
public import Euler.PacketPiolaAlgebra
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

/-! Divergence under the actual determinant-one pushforward. Jacobi's
formula controls the derivative of the Jacobian, and symmetry of the
second derivative supplies the Piola cancellation. -/

noncomputable section

namespace EulerPacketVolumeDivergence

open Set Filter ContinuousLinearMap EulerSmoothLimit EulerPacketPiola
open scoped Topology ContDiff

local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance

theorem coordinateTrace_eq_matrix A :
    coordinateTrace A = (operatorMatrix A).trace := by aesop

theorem operatorMatrix_det A :
    (operatorMatrix A).det = A.det := by
  change (operatorMatrix A).det = LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- A constant unit determinant forces the true logarithmic derivative
of the frame to have zero trace in every direction. -/
theorem determinant_derivative_trace_zero F
    (x v : Space) (A : Space ≃L[ℝ] Space)
    (hA : F x = A.toContinuousLinearMap) (hF : DifferentiableAt ℝ F x)
    (hdet : (fun y => (operatorMatrix (F y)).det) =ᶠ[𝓝 x] fun _ => (1 : ℝ)) :
    coordinateTrace ((fderiv ℝ F x v).comp A.symm.toContinuousLinearMap) = 0 := by
  let L : ℝ → Mat3 := fun s => operatorMatrix (F (x+s•v))
  let M : Mat3 := operatorMatrix ((fderiv ℝ F x v).comp A.symm.toContinuousLinearMap)
  have he : (fun s => (L s).det) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := hdet.comp_tendsto (show Tendsto (fun s => x+s•v) (𝓝 0) (𝓝 x) by
      have hc : Continuous (fun s : ℝ => x+s•v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa [zero_smul,add_zero] using
        hc.tendsto (0 : ℝ))
  have hB := (EulerDeformationVolume.determinant_hasDerivAt L (fun _ => M) 0 (fun (i j : Fin 3) ↦ show HasDerivAt (L · i j) ((M*L 0) i j) 0 by
      rw [(show M*L 0 = operatorMatrix (fderiv ℝ F x v) by
          dsimp [L]
          rw [zero_smul,add_zero,← operatorMatrix_comp]
          congr 1
          ext u
          simp [comp_apply,hA,ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.symm_apply_apply])]
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0
        ((apply ℝ Space (EuclideanSpace.single j 1)).hasFDerivAt.comp_hasDerivAt 0 (show HasDerivAt (fun s : ℝ => F (x+s•v)) (fderiv ℝ F x v) 0 by
            simpa [Function.comp_def,Pi.add_apply,id_eq,
              zero_smul,add_zero,one_smul,zero_add] using ((show HasFDerivAt F (fderiv ℝ F x) (x+(0 : ℝ)•v) by simpa [zero_smul,add_zero] using hF.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
                  ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v))))))).unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq he)
  rw [(he.eq_of_nhds : (L 0).det = 1),mul_one] at hB
  rw [coordinateTrace_eq_matrix]
  exact hB

theorem divergence_pushforward (X Y v : Space → Space) x
    (A : Space ≃L[ℝ] Space) (hX : ContDiffAt ℝ 2 X x)
    (hA : fderiv ℝ X x = A.toContinuousLinearMap)
    (hdet : (fun y => (operatorMatrix (fderiv ℝ X y)).det) =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (hleft : ∀ y, Y (X y) = y)
    (hY : DifferentiableAt ℝ Y (X x)) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y => fderiv ℝ X (Y y) (v (Y y))) (X x) = divergence v x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ X) x := by apply ((hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hw : DifferentiableAt ℝ (fun y => fderiv ℝ X (Y y) (v (Y y))) (X x) := (show DifferentiableAt ℝ (fun y => fderiv ℝ X y (v y)) (Y (X x)) by
        rw [hleft]
        exact hD.clm_apply hv).comp (X x) hY
  apply (fun (X v w : Space → Space) x
      A (hX : ContDiffAt ℝ 2 X x)
      (hA : fderiv ℝ X x = A.toContinuousLinearMap)
      (hdet : (fun y => (operatorMatrix (fderiv ℝ X y)).det) =ᶠ[𝓝 x] fun _ => (1 : ℝ))
      (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w (X x))
      (hB : (w ∘ X) =ᶠ[𝓝 x] fun y => fderiv ℝ X y (v y)) ↦ show divergence w (X x) = divergence v x by
      have hD : DifferentiableAt ℝ (fderiv ℝ X) x :=
        (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hd := EulerLagrangian.derivative_pullback_inverse w X A x (show HasFDerivAt X A.toContinuousLinearMap x by
          rw [← hA]
          exact (hX.differentiableAt two_ne_zero).hasFDerivAt) hw
      rw [hB.fderiv_eq (𝕜 := ℝ),(hD.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv,
        hA,(show (fderiv ℝ (fderiv ℝ X) x).flip (v x) = fderiv ℝ (fderiv ℝ X) x (v x) by
            apply ContinuousLinearMap.ext
            intro a
            exact (hX.isSymmSndFDerivAt (by simp)).eq a (v x))] at hd
      rw [divergence_eq_trace,← coordinateTrace_eq_linearTrace,hd,add_comp,map_add,
        (fun (A : Space ≃L[ℝ] Space) B ↦ show coordinateTrace ((A.toContinuousLinearMap.comp B).comp A.symm.toContinuousLinearMap) =
            coordinateTrace B by
            rw [(fun (A B : Space →L[ℝ] Space) ↦ show coordinateTrace (A.comp B) = coordinateTrace (B.comp A) by
                rw [coordinateTrace_eq_matrix,coordinateTrace_eq_matrix,
                  operatorMatrix_comp,operatorMatrix_comp]
                exact Matrix.trace_mul_comm _ _)]
            congr 1
            ext v
            simp),(determinant_derivative_trace_zero (fderiv ℝ X) x (v x) A hA hD hdet),add_zero,coordinateTrace_eq_linearTrace]
      rfl) X v _ x A hX hA hdet hv hw
  exact Eventually.of_forall (fun y => by simp [Function.comp_apply,hleft])

end EulerPacketVolumeDivergence
