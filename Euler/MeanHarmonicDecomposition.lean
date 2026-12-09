module

public import Euler.MeanCurlIntegration
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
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
public import Init.Tactics

@[expose] public section

/-!
The localized weak Newtonian potential produces the source's actual curl field `w`.
Its complement is distributionally harmonic wherever the cutoff is one.
-/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest EulerMeanBoundary
  EulerMeanCurlTensor EulerMeanVectorIdentities EulerMeanCurlIntegration
open scoped ContDiff

/-- Distributional harmonicity of an actual ordinary L² vector field on a set. -/
def WeakHarmonicOn (U : Set Space) (u : L2) : Prop :=
  ∀ φ : Space → Space, HasCompactSupport φ → ContDiff ℝ ∞ φ →
    tsupport φ ⊆ U → (∫ x, ⟪u x, Δ φ x⟫_ℝ) = 0

theorem l2_test_pairing u f :
    ⟪u, testValue f⟫_ℝ = ∫ x, ⟪u x, (f : Space → Space) x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testValue_ae f] with x hx
  rw [hx]

def divergenceGradient (f : Test) : L2 :=
  EulerMeanSolenoidal.testGradient (divergence (f : Space → Space))
    (divergence_compact f f.smooth f.compact) (divergence_smooth f f.smooth)

theorem solenoidal_curlcurl_pairing z (hz : z ∈ solenoidalSpace) f :
    ⟪z, testValue (curlTest (curlTest f))⟫_ℝ = -⟪z, testValue (laplacianTest f)⟫_ℝ := by
  rw [(fun f ↦ show testValue (curlTest (curlTest f)) = divergenceGradient f - testValue (laplacianTest f) by
      apply Lp.ext
      have divergenceGradient_ae :
       divergenceGradient f =ᵐ[volume] gradient (divergence (f : Space → Space)) := testGradient_ae _ _ _
      filter_upwards [testValue_ae (curlTest (curlTest f)), divergenceGradient_ae,
        testValue_ae (laplacianTest f), Lp.coeFn_sub (divergenceGradient f) (testValue (laplacianTest f))]
        with x hcc hg hl hs
      rw [hcc, hs]
      change vectorCurl (vectorCurl (f : Space → Space)) x =
        divergenceGradient f x - testValue (laplacianTest f) x
      rw [hg, hl, vectorCurl_vectorCurl f f.smooth]
      rfl), inner_sub_right]
  rw [(show ⟪z, divergenceGradient f⟫_ℝ = 0 by
      rw [real_inner_comm]
      exact hz (divergenceGradient f) ((testGradient_mem _ _ _ : divergenceGradient f ∈ gradientSpace))), zero_sub]

/-- The source's `z - w` is genuinely weakly harmonic where the actual cutoff equals one. -/
theorem weakHarmonicOn_sub_harmonicPart χ U z
    (hz : z ∈ solenoidalSpace) (hχ : ∀ x ∈ U, χ.field x = 1) :
    WeakHarmonicOn U (z - harmonicPart χ z) := by
  intro φ hc hs hA
  let f : Test := ⟨φ, hs, hc⟩
  have h₁ : ⟪weakPotential χ z, homogeneousGradient (curlTest f)⟫_ℝ =
      ⟪z, testValue (curlTest (curlTest f))⟫_ℝ := by
    rw [weakPotential_pairing, (fun χ U
      (hχ : ∀ x ∈ U, χ.field x = 1) (f : Test) (hf : tsupport (f : Space → Space) ⊆ U) ↦ show (fun x => χ.field x • (curlTest f : Space → Space) x) = vectorCurl (f : Space → Space) by
        funext x
        by_cases hx : x ∈ U
        · aesop
        · have hs : x ∉ tsupport (vectorCurl (f : Space → Space)) :=
            fun h => hx (hf (vectorCurl_support f h))
          change χ.field x • vectorCurl (f : Space → Space) x = _
          rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]) χ U hχ f hA, l2_test_pairing]
    rfl
  have h₂ := homogeneous_curl_pairing (weakPotential χ z) f
  have h₃ := solenoidal_curlcurl_pairing z hz f
  exact (l2_test_pairing (z - harmonicPart χ z) (laplacianTest f)).symm.trans (show ⟪z - harmonicPart χ z, testValue (laplacianTest f)⟫_ℝ = 0 by
      rw [inner_sub_left]
      change ⟪z, testValue (laplacianTest f)⟫_ℝ -
        ⟪curlTensor (weakPotential χ z : GradientTensor), testValue (laplacianTest f)⟫_ℝ = 0
      linarith)

end EulerMeanHarmonic
