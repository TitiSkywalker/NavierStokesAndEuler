module

public import Euler.MeanBoundaryOperator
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open ContinuousLinearMap

@[expose] public section

/-! Genuine mixed cutoff Newtonian operators and their quantitative dependence on both cutoffs. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest
open scoped ContDiff

@[ext] theorem Cutoff.ext {χ ψ : Cutoff} (h : χ.field = ψ.field) : χ = ψ := by
  cases χ
  cases ψ
  cases h
  rfl

def Cutoff.add (χ ψ : Cutoff) : Cutoff :=
  ⟨χ.field + ψ.field, χ.smooth.add ψ.smooth, χ.compact.add ψ.compact⟩

def Cutoff.scale (χ : Cutoff) (c : ℝ) : Cutoff :=
  ⟨c • χ.field, χ.smooth.const_smul c,
    χ.compact.comp_left (g := fun t => c • t) (smul_zero c)⟩

def Cutoff.sub (χ ψ : Cutoff) : Cutoff :=
  ⟨χ.field - ψ.field, χ.smooth.sub ψ.smooth, χ.compact.sub ψ.compact⟩

def Cutoff.translate (χ : Cutoff) (a : Space) : Cutoff :=
  ⟨fun x => χ.field (x+a), χ.smooth.comp (contDiff_id.add contDiff_const),
    χ.compact.comp_homeomorph (Homeomorph.addRight a)⟩

theorem cutoffCurl_add χ ψ :
    cutoffCurl (χ.add ψ) = cutoffCurl χ + cutoffCurl ψ := by
  apply ext
  intro u
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (cutoffCurl (χ.add ψ)).continuous
          ((cutoffCurl χ).continuous.add (cutoffCurl ψ).continuous)
  · intro f
    change cutoffCurl (χ.add ψ) (homogeneousGradient f) =
      cutoffCurl χ (homogeneousGradient f) + cutoffCurl ψ (homogeneousGradient f)
    simp only [cutoffCurl_on_test]
    exact (fun (χ ψ : Cutoff) f ↦ show testCurl (χ.add ψ) f = testCurl χ f + testCurl ψ f by
        apply Lp.ext
        filter_upwards [testCurl_ae (χ.add ψ) f, testCurl_ae χ f, testCurl_ae ψ f,
          Lp.coeFn_add (testCurl χ f) (testCurl ψ f)] with x hA hχ hψ ha
        rw [hA, ha]
        simp [Pi.add_apply]
        rw [hχ, hψ]
        rw [(show (fun y => (χ.add ψ).field y • (f : Space → Space) y) =
            (fun y => χ.field y • (f : Space → Space) y) +
              (fun y => ψ.field y • (f : Space → Space) y) by
            funext y
            exact add_smul _ _ _)]
        exact congrFun (vectorCurl_add (fun y => χ.field y • (f : Space → Space) y)
          (fun y => ψ.field y • (f : Space → Space) y)
          ((χ.smooth.smul f.smooth).differentiable (by simp))
          ((ψ.smooth.smul f.smooth).differentiable (by simp))) x) χ ψ f

theorem cutoffCurl_scale χ c :
    cutoffCurl (χ.scale c) = c • cutoffCurl χ := by
  apply ext
  intro u
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (cutoffCurl (χ.scale c)).continuous
        ((cutoffCurl χ).continuous.const_smul c)
  · intro f
    change cutoffCurl (χ.scale c) (homogeneousGradient f) =
      c • cutoffCurl χ (homogeneousGradient f)
    rw [cutoffCurl_on_test, cutoffCurl_on_test]
    exact (fun χ c f ↦ show testCurl (χ.scale c) f = c • testCurl χ f by
        apply Lp.ext
        filter_upwards [testCurl_ae (χ.scale c) f, testCurl_ae χ f,
          Lp.coeFn_smul c (testCurl χ f)] with x hA hχ hs
        rw [hA, hs]
        simp [Pi.smul_apply]
        rw [hχ]
        rw [(show (fun y => (χ.scale c).field y • (f : Space → Space) y) =
            c • (fun y => χ.field y • (f : Space → Space) y) by
            funext y
            exact smul_assoc c (χ.field y) ((f : Space → Space) y))]
        exact congrFun (vectorCurl_smul c (fun y => χ.field y • (f : Space → Space) y)
          ((χ.smooth.smul f.smooth).differentiable (by simp))) x) χ c f

theorem cutoffCurl_sub χ ψ :
    cutoffCurl (χ.sub ψ) = cutoffCurl χ - cutoffCurl ψ := by
  have heq : χ.sub ψ = χ.add (ψ.scale (-1)) := by
    apply Cutoff.ext
    ext x
    simp [Cutoff.sub, Cutoff.add, Cutoff.scale, sub_eq_add_neg]
  rw [heq, cutoffCurl_add, cutoffCurl_scale]
  apply ext
  intro u
  change cutoffCurl χ u + (-1 : ℝ) • cutoffCurl ψ u = cutoffCurl χ u - cutoffCurl ψ u
  simp only [neg_one_smul ℝ, sub_eq_add_neg]

theorem weakPotential_add χ ψ :
    weakPotential (χ.add ψ) = weakPotential χ + weakPotential ψ := by simp [weakPotential, cutoffCurl_add, map_add]

theorem weakPotential_scale χ c :
    weakPotential (χ.scale c) = c • weakPotential χ := by simp [weakPotential, cutoffCurl_scale, map_smul]

theorem weakPotential_sub χ ψ :
    weakPotential (χ.sub ψ) = weakPotential χ - weakPotential ψ := by
  rw [(show χ.sub ψ = χ.add (ψ.scale (-1)) by
      apply Cutoff.ext
      ext x
      simp [Cutoff.sub, Cutoff.add, Cutoff.scale, sub_eq_add_neg]), weakPotential_add, weakPotential_scale]
  apply ext
  intro z
  change weakPotential χ z + (-1 : ℝ) • weakPotential ψ z = weakPotential χ z - weakPotential ψ z
  simp only [neg_one_smul ℝ, sub_eq_add_neg]

/-- The literal weak `curl χ (-Δ)⁻¹ ψ curl` operator. -/
def mixedBoundaryOperator (χ ψ : Cutoff) : L2 →L[ℝ] L2 :=
  (cutoffCurl χ).comp (weakPotential ψ)

theorem mixedBoundaryOperator_diagonal χ :
    mixedBoundaryOperator χ χ = boundaryOperator χ := rfl

end EulerMeanBoundary
