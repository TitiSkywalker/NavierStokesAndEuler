module

public import Euler.MeanScalarProductDerivatives
public import Euler.MeanVectorIdentities
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
open EuclideanSpace

@[expose] public section

/-! The ordinary curl identity for the Euler convection term on ℝ³. -/

noncomputable section

namespace EulerComparatorCurlTransport

open InnerProductSpace EulerSmoothLimit EulerVectorCalculus EulerMeanCutoffCurl
  EulerMeanHarmonic EulerMeanVectorIdentities EulerMeanBoundary
open scoped ContDiff

theorem fderiv_apply_coordinate_sum (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    x v i :
    (fderiv ℝ f x v) i =
      ∑ j, v j * partialDerivative (f · i) j x := by
  rw [← fderiv_coordinate f x (hf.differentiable (by simp)).differentiableAt i v]
  calc
    _ = fderiv ℝ (f · i) x
        (∑ j, v j • single j 1) :=
      congrArg (fderiv ℝ (f · i) x) (show ∑ j, v j • (single j 1 : Space) = v by
          simpa [basisFun_repr, basisFun_apply] using
            (basisFun (Fin 3) ℝ).sum_repr v).symm
    _ = _ := by simp [map_sum, map_smul, smul_eq_mul, partialDerivative]

theorem vectorCurl_neg f (hf : Differentiable ℝ f) :
    vectorCurl (-f) = -vectorCurl f := by
  simpa [neg_one_smul] using vectorCurl_smul (-1) f hf

/-- Taking curl removes pressure and gives the Euler vorticity right-hand side. -/
theorem vectorCurl_euler_rhs u (p : Space → ℝ)
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) x
    (hdiv : divergence u x = 0) :
    vectorCurl (fun y => -fderiv ℝ u y (u y) - gradient p y) x =
      fderiv ℝ u x (vectorCurl u x) - fderiv ℝ (vectorCurl u) x (u x) := by
  have hc : Differentiable ℝ (fun y => fderiv ℝ u y (u y)) :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply hu).differentiable (by simp)
  change vectorCurl (-(fun y => fderiv ℝ u y (u y)) - gradient p) x = _
  rw [(fun (f g : Space → Space)
      (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) ↦ show vectorCurl (f-g) = vectorCurl f - vectorCurl g by
      rw [sub_eq_add_neg, vectorCurl_add f (-g) hf hg.neg, vectorCurl_neg g hg,
        sub_eq_add_neg]) _ _ hc.neg ((EulerMeanSolenoidal.contDiff_gradient hp).differentiable (by simp) : Differentiable ℝ (gradient p)), vectorCurl_neg _ hc]
  simp [Pi.sub_apply, Pi.neg_apply, (show vectorCurl (gradient p) x = 0 by
      ext i
      simp [vectorCurl, curl_apply, gradient_coordinate]
      exact sub_eq_zero.2 (partialDerivative_comm p (hp.of_le (by simp)) (i+2) (i+1) x)),
    (show vectorCurl (fun y => fderiv ℝ u y (u y)) x =
   fderiv ℝ (vectorCurl u) x (u x) - fderiv ℝ u x (vectorCurl u x) by
        simpa [hdiv, zero_smul, add_zero] using (show vectorCurl (fun y => fderiv ℝ u y (u y)) x =
         fderiv ℝ (vectorCurl u) x (u x) - fderiv ℝ u x (vectorCurl u x) +
         divergence u x • vectorCurl u x by
            have hc (i : Fin 3) : ContDiff ℝ ∞ (u · i) := (contDiff_piLp 2).1 hu i
            have hp (i j : Fin 3) : ContDiff ℝ ∞ (partialDerivative (u · i) j) :=
              contDiff_partialDerivative _ (hc i) j
            have hA (i k : Fin 3) :
                partialDerivative (fun y => (fderiv ℝ u y (u y)) i) k x =
                  ∑ j,
                    (partialDerivative (u · i) j x *
                      partialDerivative (u · j) k x +
                    u x j * partialDerivative (partialDerivative (u · i) j) k x) := by
              rw [(fun i ↦ show (fun y => (fderiv ℝ u y (u y)) i) =
                  fun y => ∑ j, u y j * partialDerivative (u · i) j y by
                  funext y
                  exact fderiv_apply_coordinate_sum u hu y (u y) i) i, partialDerivative_sum _ (fun j => (hc j).mul (hp i j))]
              apply Finset.sum_congr rfl
              intro j _
              exact partialDerivative_mul
                ((hc j).differentiable (by simp)).differentiableAt
                ((hp i j).differentiable (by simp)).differentiableAt k
            ext i
            simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            rw [fderiv_apply_coordinate_sum (vectorCurl u) (vectorCurl_smooth u hu) x (u x) i,
              fderiv_apply_coordinate_sum u hu x (vectorCurl u x) i]
            simp [(fun (i k : Fin 3) ↦ show partialDerivative (vectorCurl u · i) k x =
                  partialDerivative (partialDerivative (u · (i+2)) (i+1)) k x -
                  partialDerivative (partialDerivative (u · (i+1)) (i+2)) k x by
                simp [vectorCurl, curl_apply]
                exact partialDerivative_sub _ _ (hp _ _) (hp _ _) k x), divergence_coordinate_sum u hu]
            conv_lhs => simp only [vectorCurl, curl_apply]
            rw [hA, hA]
            simp [vectorCurl, curl_apply]
            fin_cases i <;>
              norm_num [Fin.sum_univ_three, Fin.add_def] <;>
              simp [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] <;>
              simp [(fun a ↦ ((partialDerivative_comm _ ((hc a).of_le (by simp)) 0 1 x) : partialDerivative (partialDerivative (u · a) 0) 1 x =
                  partialDerivative (partialDerivative (u · a) 1) 0 x)), (fun a ↦ ((partialDerivative_comm _ ((hc a).of_le (by simp)) 0 2 x) : partialDerivative (partialDerivative (u · a) 0) 2 x =
                  partialDerivative (partialDerivative (u · a) 2) 0 x)), (fun a ↦ ((partialDerivative_comm _ ((hc a).of_le (by simp)) 1 2 x) : partialDerivative (partialDerivative (u · a) 1) 2 x =
                  partialDerivative (partialDerivative (u · a) 2) 1 x))] <;> ring!)), sub_zero, neg_sub]

end EulerComparatorCurlTransport
