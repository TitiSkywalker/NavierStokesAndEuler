module

public import Euler.MeanSolenoidalTranslation
public import Euler.MeanBoundaryMixed
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The actual translation action on homogeneous gradients and localized Newtonian operators. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest
open scoped ContDiff

def l2TranslationEquiv (a : Space) : L2 ≃ₗᵢ[ℝ] L2 :=
  LinearIsometryEquiv.ofSurjective (translation a) (fun u =>
    ⟨translation (-a) u, by rw [translation_add, add_neg_cancel, translation_zero]⟩)

def gradientTranslation (a : Space) : GradientTensor ≃ₗᵢ[ℝ] GradientTensor :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => l2TranslationEquiv a)

def translatedTest (a : Space) (f : Test) : Test :=
  ⟨fun x => (f : Space → Space) (x+a), f.smooth.comp (contDiff_id.add contDiff_const),
    f.compact.comp_homeomorph (Homeomorph.addRight a)⟩

theorem testGradient_translated a f :
    EulerMeanGradientTest.testGradient (translatedTest a f) =
      gradientTranslation a (EulerMeanGradientTest.testGradient f) := by
  ext i : 1
  change derivativeColumn (translatedTest a f) i = translation a (derivativeColumn f i)
  apply Lp.ext
  filter_upwards [derivativeColumn_ae (translatedTest a f) i,
    translation_ae a (derivativeColumn f i),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (derivativeColumn_ae f i)] with x ht ha hf
  simp only [ht, ha, hf]
  change fderiv ℝ (fun y => (f : Space → Space) (y+a)) x _ = _
  rw [fderiv_comp_add_right]

theorem gradientTranslation_homogeneous a (u : homogeneousSpace) :
    gradientTranslation a (u : GradientTensor) ∈ homogeneousSpace := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact EulerMeanGradientTest.testGradient.range.isClosed_topologicalClosure.preimage
      ((gradientTranslation a).continuous.comp continuous_subtype_val)
  · intro f
    change gradientTranslation a (EulerMeanGradientTest.testGradient f) ∈ homogeneousSpace
    rw [← testGradient_translated]
    exact EulerMeanGradientTest.testGradient.range.le_topologicalClosure
      (LinearMap.mem_range_self _ _)

def homogeneousTranslation (a : Space) : homogeneousSpace →ₗᵢ[ℝ] homogeneousSpace where
  toFun u := ⟨gradientTranslation a (u : GradientTensor), gradientTranslation_homogeneous a u⟩
  map_add' u v := by apply Subtype.ext; exact map_add (gradientTranslation a) _ _
  map_smul' c u := by apply Subtype.ext; exact map_smul (gradientTranslation a) c _
  norm_map' u := (gradientTranslation a).norm_map (u : GradientTensor)

theorem homogeneousTranslation_add a b u :
    homogeneousTranslation a (homogeneousTranslation b u) = homogeneousTranslation (a+b) u := by
  apply Subtype.ext
  exact (fun G ↦ show gradientTranslation a (gradientTranslation b G) = gradientTranslation (a+b) G by
      ext i : 1
      exact translation_add a b (G i)) (u : GradientTensor)

theorem homogeneousTranslation_zero u : homogeneousTranslation 0 u = u := by
  apply Subtype.ext
  exact (fun G ↦ show gradientTranslation 0 G = G by
      ext i : 1
      exact translation_zero (G i)) (u : GradientTensor)

/-- Translating the output translates both the cutoff and the homogeneous potential. -/
theorem cutoffCurl_translation a χ u :
    translation a (cutoffCurl χ u) = cutoffCurl (χ.translate a) (homogeneousTranslation a u) := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq ((translation a).continuous.comp (cutoffCurl χ).continuous)
      ((cutoffCurl (χ.translate a)).continuous.comp (homogeneousTranslation a).continuous)
  · intro f
    rw [(fun a f ↦ show homogeneousTranslation a (homogeneousGradient f) = homogeneousGradient (translatedTest a f) by
        apply Subtype.ext
        exact (testGradient_translated a f).symm), cutoffCurl_on_test, cutoffCurl_on_test]
    exact (fun a χ f ↦ show translation a (testCurl χ f) = testCurl (χ.translate a) (translatedTest a f) by
        apply Lp.ext
        filter_upwards [translation_ae a (testCurl χ f),
          (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
            (testCurl_ae χ f), testCurl_ae (χ.translate a) (translatedTest a f)] with x ha hχ ht
        rw [ha, hχ, ht]
        exact ((fun a f x ↦ show vectorCurl (fun y => f (y+a)) x = vectorCurl f (x+a) by
            ext i
            simp [vectorCurl, curl_apply, partialDerivative]
            rw [(fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => f y (i+2)) (x := x) a), (fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => f y (i+1)) (x := x) a)]) a (fun y => χ.field y • (f : Space → Space) y) x).symm) a χ f

theorem mixedBoundaryOperator_translation a χ ψ z :
    translation a (mixedBoundaryOperator χ ψ z) =
      mixedBoundaryOperator (χ.translate a) (ψ.translate a) (translation a z) := by
  change translation a (cutoffCurl χ (weakPotential ψ z)) =
    cutoffCurl (χ.translate a) (weakPotential (ψ.translate a) (translation a z))
  rw [cutoffCurl_translation, (fun a χ z ↦ show homogeneousTranslation a (weakPotential χ z) = weakPotential (χ.translate a) (translation a z) by
      apply ext_inner_right ℝ
      intro v
      calc
        _ = ⟪weakPotential χ z, homogeneousTranslation (-a) v⟫_ℝ :=
          (fun (u v : homogeneousSpace) ↦ show ⟪homogeneousTranslation a u, v⟫_ℝ = ⟪u, homogeneousTranslation (-a) v⟫_ℝ by
              calc
                _ = ⟪homogeneousTranslation a u,
                    homogeneousTranslation a (homogeneousTranslation (-a) v)⟫_ℝ := by
                  simp only [homogeneousTranslation_add, add_neg_cancel, homogeneousTranslation_zero]
                _ = _ := (homogeneousTranslation a).inner_map_map _ _) _ _
        _ = ⟪z, cutoffCurl χ (homogeneousTranslation (-a) v)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left (cutoffCurl χ) _ z
        _ = ⟪translation a z, translation a (cutoffCurl χ (homogeneousTranslation (-a) v))⟫_ℝ :=
          ((translation a).inner_map_map _ _).symm
        _ = ⟪translation a z, cutoffCurl (χ.translate a) v⟫_ℝ := by
          simp only [cutoffCurl_translation, homogeneousTranslation_add, add_neg_cancel, homogeneousTranslation_zero]
        _ = _ := (ContinuousLinearMap.adjoint_inner_left (cutoffCurl (χ.translate a)) v _).symm)]

end EulerMeanBoundary
