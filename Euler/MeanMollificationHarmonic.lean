module

public import Euler.MeanMollifierLimit
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open ContinuousLinearMap

@[expose] public section

/-! Differentiating an actual compact mollifier transfers the distributional Laplacian to the kernel. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff Convolution

theorem partialDerivative_convolution_right f g
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    i :
    partialDerivative (f ⋆[lsmul ℝ ℝ, volume] g) i =
      f ⋆[lsmul ℝ ℝ, volume] partialDerivative g i := by
  funext x
  unfold partialDerivative
  rw [(hgc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf
    (hg.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hf (hgc.fderiv ℝ)
    (hg.fderiv_right (m := ∞) (by simp)).continuous x (EuclideanSpace.single i 1)

/-- Actual compact mollification turns weak harmonicity into classical harmonicity in the interior. -/
theorem scalarMollification_harmonic φ
    f (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : Space) 1) f)
    (hr : φ.rOut ≤ 1/4) :
    ∀ x ∈ Metric.ball (0 : Space) (1/2 : ℝ), Δ (scalarMollification φ f) x = 0 := by
  have heq := convolution_flip (L := lsmul ℝ ℝ)
    (μ := (volume : Measure Space)) (f := f) (g := φ.normed volume)
  rw [(show (lsmul ℝ ℝ).flip = lsmul ℝ ℝ by
      apply ext
      intro a
      apply ext
      intro b
      exact mul_comm b a)] at heq
  change ∀ x ∈ Metric.ball (0 : Space) (1/2 : ℝ),
    Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x = 0
  rw [heq]
  intro x hx
  apply (fun U (f g : Space → ℝ)
      (hf : LocallyIntegrable f volume) (hh : ScalarWeakHarmonicOn U f)
      (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) x
      hsupport ↦ show Δ (f ⋆[lsmul ℝ ℝ, volume] g) x = 0 by
      rw [(show Δ (f ⋆[lsmul ℝ ℝ, volume] g) =
       f ⋆[lsmul ℝ ℝ, volume] Δ g by
          have hd (i : Fin 3) : ContDiff ℝ ∞ (partialDerivative g i) :=
            contDiff_partialDerivative g hg i
          have hdc (i : Fin 3) : HasCompactSupport (partialDerivative g i) :=
            hgc.fderiv_apply ℝ (EuclideanSpace.single i 1)
          funext x
          rw [laplacian_eq_coordinate_sum _ (hgc.contDiff_convolution_right (lsmul ℝ ℝ) hf hg : ContDiff ℝ ∞ (f ⋆[lsmul ℝ ℝ, volume] g))]
          simp_rw [partialDerivative_convolution_right f g hf hg hgc,
            partialDerivative_convolution_right f _ hf (hd _) (hdc _)]
          simp [convolution_def, lsmul_apply, smul_eq_mul]
          simp_rw [laplacian_eq_coordinate_sum g hg, Finset.mul_sum]
          exact (integral_finsetSum Finset.univ (fun i _ => (fun i ↦ (((hdc i).fderiv_apply ℝ (EuclideanSpace.single i 1)).convolutionExists_right
              (lsmul ℝ ℝ) hf (contDiff_partialDerivative _ (hd i) i).continuous x : Integrable
              (fun y => f y * partialDerivative (partialDerivative g i) i (x-y)) volume)) i)).symm), convolution_def]
      change (∫ y, f y * Δ g (x-y)) = 0
      simpa [(fun (g : Space → ℝ) hg (a x : Space) ↦ show Δ (fun y => g (a-y)) x = Δ g (a-x) by
          have h := laplacian_comp_const_smul (fun y => g (a+y))
            (hg.comp (contDiff_const.add contDiff_id)) (-1) x
          rw [(fun (g : Space → ℝ) (a x : Space) ↦ show Δ (fun y => g (a+y)) x = Δ g (a+x) by
              rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
                laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
              simp [iteratedFDeriv_comp_add_left])] at h
          simpa [neg_one_smul, neg_one_sq, one_mul, sub_eq_add_neg] using h) g hg] using (hh (fun y => g (x-y)) (hgc.comp_homeomorph (Homeomorph.subLeft x) : HasCompactSupport (fun y => g (x-y))) (hg.comp (contDiff_const.sub contDiff_id) : ContDiff ℝ ∞ (fun y => g (x-y))) hsupport)) (Metric.ball (0 : Space) 1) f (φ.normed volume)
    (hf.locallyIntegrable (by norm_num)) hh φ.contDiff_normed φ.hasCompactSupport_normed x
  intro y hy
  have hd := (fun φ x ↦ show tsupport (fun y => φ.normed volume (x-y)) ⊆ Metric.closedBall x φ.rOut by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      change ‖y-x‖ ≤ φ.rOut
      rw [norm_sub_rev]
      exact (show ‖x-y‖ < φ.rOut by
          have hy' : x-y ∈ Function.support (φ.normed (volume : Measure Space)) := hy
          simpa [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] using hy').le) φ x hy
  have htriangle := dist_triangle y x (0 : Space)
  simp [Metric.mem_ball, Metric.mem_closedBall] at hx hd htriangle ⊢
  linarith

theorem interiorMollifier_harmonic f (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : Space) 1) f) n :
    ∀ x ∈ Metric.ball (0 : Space) (1/2 : ℝ),
      Δ (scalarMollification (interiorMollifier n) f) x = 0 := by grind [scalarMollification_harmonic, interiorMollifier_rOut_le]

end EulerMeanHarmonic
