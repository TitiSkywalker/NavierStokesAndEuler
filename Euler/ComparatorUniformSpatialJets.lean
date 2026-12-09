module

public import Euler.ScalarEulerVorticity
public import Euler.CompactSpatialJets
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Uniform spatial derivative energies for a Comparator solution whose
vorticity stays in one compact set on a finite time interval. Ordinary joint
smoothness supplies the compact source bounds, and elliptic recovery supplies
the velocity derivative bounds. -/

noncomputable section


open Set MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanHarmonic EulerMeanVectorIdentities EulerMeanCutoffCurl EulerComparatorRecovery
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3
open scoped ContDiff Topology

variable {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- A Comparator solution with common compact vorticity support has uniform
energies for all genuine scalar coordinate derivatives of its velocity. -/
theorem component_word_energy_uniform_of_commonCompactCurl
    T K (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K)
    j word :
    ∃ B, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, wordDerivative word (v · t j) x ^ 2) ≤ B := by
  let u (t : Icc (0 : ℝ) T) : Space → Space := fun x => v x (t : ℝ)
  obtain ⟨B, hB⟩ := component_wordDerivative_energy_uniform u
    (fun t => h.velocity_contDiff t t.property.1)
    (fun t => h.velocity_memLp t t.property.1)
    (fun t x => h.div_free x t t.property.1)
    (fun t => hK.of_isClosed_subset (isClosed_tsupport _) (hsupport t t.property))
    (show ∃ B, ∀ t, (∫ x, ‖u t x‖ ^ 2) ≤ B by
        obtain ⟨B, hB⟩ := h.globally_bounded_energy
        exact ⟨B, fun t => (hB t t.property.1).le⟩) (fun a w ↦ show ∃ B,
      ∀ t,
        (∫ x, wordDerivative w (Δ (u t) · a) x ^ 2) ≤ B by
        obtain ⟨B, hB⟩ := (fun T K (hK : IsCompact K)
          (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K)
          j word ↦ show ∃ B, ∀ t ∈ Icc (0 : ℝ) T,
            (∫ x, wordDerivative word (fun y => Δ (v · t) y j) x ^ 2) ≤ B by
            apply wordDerivative_energy_uniform_of_compact_support
              (fun z => Δ (v · z.1) z.2 j) T K hK
            · exact ((show ContDiffOn ℝ ∞ (fun z => Δ (v · z.1) z.2 j)
             (Ici 0 ×ˢ (univ : Set Space)) by
                apply (joint_scalar_laplacian_contDiffOn ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn h.velocity_joint_contDiffOn : ContDiffOn ℝ ∞ (fun z => v z.2 z.1 j)
                    (Ici 0 ×ˢ (univ : Set Space)))).congr
                intro z hz
                exact vector_laplacian_coordinate (v · z.1) (h.velocity_contDiff z.1 hz.1) z.2 j)).mono
                (by intro z hz; exact ⟨hz.1.1, hz.2⟩)
            · intro t ht
              exact (tsupport_comp_subset (g := fun q => q j) rfl (Δ (v · t))).trans
                (((fun t ht ↦ show tsupport (Δ (v · t)) ⊆ tsupport (vectorCurl (v · t)) by
                    rw [(show Δ (v · t) = -vectorCurl (vectorCurl (v · t)) by
                        have hi := vectorCurl_vectorCurl (v · t) (h.velocity_contDiff t ht)
                        rw [(show gradient (EulerSmoothLimit.divergence (v · t)) = 0 by
                            rw [show EulerSmoothLimit.divergence (v · t) = (fun _ => (0 : ℝ)) from
                              funext (h.div_free · t ht)]
                            funext x
                            exact gradient_fun_const x 0), zero_sub] at hi
                        rw [hi, neg_neg]), tsupport_neg]
                    exact vectorCurl_support _) t ht.1).trans (hsupport t ht)))
          T K hK hsupport a w
        exact ⟨B, fun t => hB t t.property⟩) j word
  exact ⟨B, fun t ht => hB ⟨t, ht⟩⟩

end Euler.EulerExistenceAndSmoothnessR3
