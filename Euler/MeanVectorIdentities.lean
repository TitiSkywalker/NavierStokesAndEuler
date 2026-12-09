module

public import Euler.MeanCurlTensor
public import Euler.MeanHarmonicDerivatives
public import Aesop.BuiltinRules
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
open EuclideanSpace

@[expose] public section

/-! Ordinary smooth vector-calculus identities with the canonical Mathlib Laplacian. -/

noncomputable section

namespace EulerMeanVectorIdentities

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest EulerMeanHarmonic
open scoped ContDiff

def vectorPartial (f : Space → Space) (i : Fin 3) (x : Space) : Space :=
  fderiv ℝ f x (single i 1)

theorem vectorPartial_smooth f (hf : ContDiff ℝ ∞ f) i :
    ContDiff ℝ ∞ (vectorPartial f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem vectorPartial_compact f (hc : HasCompactSupport f) i :
    HasCompactSupport (vectorPartial f i) := hc.fderiv_apply ℝ (single i 1)

theorem vector_laplacian_coordinate (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    x i :
    (Δ f x) i = Δ (f · i) x := (((hf.of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 f x).laplacian_CLM_comp_left (l := proj i)).symm

theorem vector_laplacian_eq_sum f (hf : ContDiff ℝ ∞ f) :
    Δ f = fun x => ∑ i, vectorPartial (vectorPartial f i) i x := by
  funext x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp [basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change _ = (fderiv ℝ (fderiv ℝ f · (EuclideanSpace.single i 1)) x)
    (single i 1)
  rw [fderiv_clm_apply (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt : DifferentiableAt ℝ (fderiv ℝ f) x) (differentiableAt_const _)]
  simp

theorem vector_laplacian_smooth (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  rw [vector_laplacian_eq_sum f hf]
  exact ContDiff.sum (fun i _ => vectorPartial_smooth _ (vectorPartial_smooth f hf i) i)

theorem vector_laplacian_compact (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  rw [vector_laplacian_eq_sum f hf]
  simp [Fin.sum_univ_three]
  exact ((vectorPartial_compact _ (vectorPartial_compact f hc 0) 0).add
    (vectorPartial_compact _ (vectorPartial_compact f hc 1) 1)).add
    (vectorPartial_compact _ (vectorPartial_compact f hc 2) 2)

theorem vectorCurl_smooth f (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vectorCurl f) := contDiff_curl _ ((contDiff_piLp 2).1 hf)

theorem vectorCurl_support f : tsupport (vectorCurl f) ⊆ tsupport f :=
  tsupport_curl_subset _ _ (isClosed_tsupport f)
    (fun i => tsupport_comp_subset (g := fun v : Space => v i) rfl f)

theorem vectorCurl_compact f (hc : HasCompactSupport f) :
    HasCompactSupport (vectorCurl f) := hc.of_isClosed_subset
      (isClosed_tsupport _) (vectorCurl_support f)

def curlTest (f : Test) : Test :=
  ⟨vectorCurl (f : Space → Space), vectorCurl_smooth f f.smooth, vectorCurl_compact f f.compact⟩

def laplacianTest (f : Test) : Test :=
  ⟨Δ (f : Space → Space), vector_laplacian_smooth f f.smooth,
    vector_laplacian_compact f f.smooth f.compact⟩

theorem divergence_coordinate_sum f (hf : ContDiff ℝ ∞ f) :
    divergence f = fun x => ∑ i, partialDerivative (f · i) i x := by
  funext x
  rw [divergence_eq_coordinate_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (fderiv_coordinate f x ((hf.differentiable (by simp)).differentiableAt)
    i (single i 1)).symm

theorem divergence_smooth f (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (divergence f) := by
  rw [divergence_coordinate_sum f hf]
  exact ContDiff.sum (fun i _ => contDiff_partialDerivative _ ((contDiff_piLp 2).1 hf i) i)

theorem partialDerivative_sub f g (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) i x :
    partialDerivative (fun y => f y - g y) i x = partialDerivative f i x - partialDerivative g i x := by
  unfold partialDerivative
  rw [fderiv_fun_sub ((hf.differentiable (by simp)).differentiableAt)
    ((hg.differentiable (by simp)).differentiableAt)]
  rfl

/-- The classical curl-curl identity, with genuine Fréchet derivatives and canonical Laplacian. -/
theorem vectorCurl_vectorCurl f (hf : ContDiff ℝ ∞ f) :
    vectorCurl (vectorCurl f) = gradient (divergence f) - Δ f := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (f · i) := (contDiff_piLp 2).1 hf i
  have hA (a i j : Fin 3) (x : Space) :
      partialDerivative (partialDerivative (f · a) i) j x =
        partialDerivative (partialDerivative (f · a) j) i x :=
    partialDerivative_comm _ ((hc a).of_le (by simp)) i j x
  funext x
  let d (a i j : Fin 3) := partialDerivative (partialDerivative (f · a) i) j x
  ext i
  simp [Pi.sub_apply, PiLp.sub_apply, gradient_coordinate, vector_laplacian_coordinate f hf,
    divergence_coordinate_sum f hf,
    partialDerivative_sum _ (fun j => contDiff_partialDerivative _ (hc j) j),
    laplacian_eq_coordinate_sum _ (hc i), vectorCurl, curl_apply, (fun (a b c d e : Fin 3) x ↦ (partialDerivative_sub _ _ (contDiff_partialDerivative _ (hc a) b)
        (contDiff_partialDerivative _ (hc c) d) e x : partialDerivative (fun y => partialDerivative (f · a) b y -
        partialDerivative (f · c) d y) e x =
      partialDerivative (partialDerivative (f · a) b) e x -
        partialDerivative (partialDerivative (f · c) d) e x))]
  fin_cases i <;> norm_num [Fin.sum_univ_three, Fin.add_def]
  · change d 1 0 1 - d 0 1 1 - (d 0 2 2 - d 2 0 2) =
          d 0 0 0 + d 1 1 0 + d 2 2 0 - (d 0 0 0 + d 0 1 1 + d 0 2 2)
    have h₁ : d 1 0 1 = d 1 1 0 := hA 1 0 1 x
    have h₂ : d 2 0 2 = d 2 2 0 := hA 2 0 2 x
    linarith
  · change d 2 1 2 - d 1 2 2 - (d 1 0 0 - d 0 1 0) =
          d 0 0 1 + d 1 1 1 + d 2 2 1 - (d 1 0 0 + d 1 1 1 + d 1 2 2)
    have h₁ : d 0 1 0 = d 0 0 1 := hA 0 1 0 x
    have h₂ : d 2 1 2 = d 2 2 1 := hA 2 1 2 x
    linarith
  · change d 0 2 0 - d 2 0 0 - (d 2 1 1 - d 1 2 1) =
          d 0 0 2 + d 1 1 2 + d 2 2 2 - (d 2 0 0 + d 2 1 1 + d 2 2 2)
    have h₁ : d 0 2 0 = d 0 0 2 := hA 0 2 0 x
    have h₂ : d 1 2 1 = d 1 1 2 := hA 1 2 1 x
    linarith

theorem divergence_compact f (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : HasCompactSupport (divergence f) := by
  rw [divergence_coordinate_sum f hf]
  have hA (i : Fin 3) : HasCompactSupport (partialDerivative (f · i) i) :=
    (hc.comp_left (g := fun v : Space => v i) rfl).fderiv_apply ℝ (single i 1)
  simp [Fin.sum_univ_three]
  change HasCompactSupport (partialDerivative (f · 0) 0 +
    partialDerivative (f · 1) 1 + partialDerivative (f · 2) 2)
  exact ((hA 0).add (hA 1)).add (hA 2)

/-- The ordinary curl commutes with the canonical vector-valued Laplacian. -/
theorem laplacian_vectorCurl f (hf : ContDiff ℝ ∞ f) :
    Δ (vectorCurl f) = vectorCurl (Δ f) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (f · i) := (contDiff_piLp 2).1 hf i
  funext x
  ext i
  rw [vector_laplacian_coordinate _ (vectorCurl_smooth f hf)]
  change Δ (partialDerivative (f · (i+2)) (i+1) -
      partialDerivative (f · (i+1)) (i+2)) x =
    partialDerivative (fun y => (Δ f y) (i+2)) (i+1) x -
      partialDerivative (fun y => (Δ f y) (i+1)) (i+2) x
  rw [((contDiff_partialDerivative _ (hc (i+2)) (i+1)).of_le (by simp)).contDiffAt.laplacian_sub
    ((contDiff_partialDerivative _ (hc (i+1)) (i+2)).of_le (by simp)).contDiffAt]
  simp [laplacian_partialDerivative _ (hc _), (fun i ↦ ((funext fun y => vector_laplacian_coordinate f hf y i) : (fun y => (Δ f y) i) = Δ (f · i)))]

end EulerMeanVectorIdentities
