module

public import Euler.DivCurlRecovery
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-! Joint spatial coordinate derivatives and uniform energy bounds for
families supported in a fixed compact set. -/

noncomputable section

open Set MeasureTheory Laplacian EulerSmoothLimit EulerVectorCalculus EulerMeanHarmonic
open scoped ContDiff Topology

namespace EulerComparatorRecovery
open scoped ContDiff Topology

theorem joint_scalar_partialDerivative_contDiffOn
    {u} {S : Set ℝ}
    (hu : ContDiffOn ℝ ∞ u (S ×ˢ (univ : Set Space))) i :
    ContDiffOn ℝ ∞ (fun z =>
      partialDerivative (fun y => u (z.1, y)) i z.2) (S ×ˢ (univ : Set Space)) := by
  exact (show ContDiffOn ℝ ∞ (fun z =>
      fderiv ℝ (fun y => u (z.1, y)) z.2) (S ×ˢ (univ : Set Space)) by
      intro z hz
      simpa [fderivWithin_univ] using (ContDiffWithinAt.fderivWithin
          (𝕜 := ℝ) (n := ∞) (m := ∞)
          (f := fun z y => u (z.1, y))
          (s := S ×ˢ (univ : Set Space)) (t := (univ : Set Space))
          (g := fun z => z.2)
          (show ContDiffWithinAt ℝ ∞
          (fun q => u (q.1.1, q.2))
          ((S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Space)) (z, z.2) by
              apply (hu z hz).comp (z, z.2)
                (contDiffWithinAt_fst.fst.prodMk contDiffWithinAt_snd)
              intro q hq
              exact ⟨hq.1.1, mem_univ _⟩) contDiffWithinAt_snd uniqueDiffOn_univ (by simp) hz
          (by intro z hz; exact mem_univ _))).clm_apply contDiffOn_const

theorem joint_scalar_laplacian_contDiffOn
    {u : ℝ × Space → ℝ} {S}
    (hu : ContDiffOn ℝ ∞ u (S ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (fun z => Δ (fun y => u (z.1, y)) z.2)
      (S ×ˢ (univ : Set Space)) := by
  apply (ContDiffOn.sum (fun i _ => joint_scalar_partialDerivative_contDiffOn
      (joint_scalar_partialDerivative_contDiffOn hu i) i) : ContDiffOn ℝ ∞ (fun z => ∑ i,
      partialDerivative (partialDerivative (fun y => u (z.1, y)) i) i z.2)
      (S ×ˢ (univ : Set Space))).congr
  intro z hz
  exact laplacian_eq_coordinate_sum _ (hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨hz.1, mem_univ _⟩) : ContDiff ℝ ∞ (fun y => u (z.1, y))) z.2

theorem tsupport_wordDerivative_subset word f :
    tsupport (wordDerivative word f) ⊆ tsupport f := by
  induction word with
  | nil => exact Subset.rfl
  | cons i word ih =>
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

theorem wordDerivative_energy_uniform_of_compact_support
    f T K (hK : IsCompact K)
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x => f (t, x)) ⊆ K)
    word :
    ∃ B, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, wordDerivative word (fun y => f (t, y)) x ^ 2) ≤ B := by
  obtain ⟨B, hB⟩ := (fun {E : Type} [NormedAddCommGroup E]
      (f : ℝ × Space → E) T K (hK : IsCompact K)
      (hf : ContinuousOn f (Icc (0 : ℝ) T ×ˢ K))
      (hsupport : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, f (t, x) = 0) ↦ show ∃ B, ∀ t ∈ Icc (0 : ℝ) T, (∫ x, ‖f (t, x)‖ ^ 2) ≤ B by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hf
      refine ⟨(max C 0) ^ 2 * volume.real K, ?_⟩
      intro t ht
      rw [(show (fun x => ‖f (t, x)‖ ^ 2) =
          K.indicator (fun x => ‖f (t, x)‖ ^ 2) by
          funext x
          by_cases hx : x ∈ K
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx, hsupport t ht x hx]), integral_indicator hK.measurableSet]
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hC (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)) 2)
    (fun z => wordDerivative word (fun y => f (z.1, y)) z.2)
    T K hK
    (((fun {u : ℝ × Space → ℝ} {S : Set ℝ}
   (hu : ContDiffOn ℝ ∞ u (S ×ˢ (univ : Set Space))) ↦ show ContDiffOn ℝ ∞ (fun z =>
   wordDerivative word (fun y => u (z.1, y)) z.2) (S ×ˢ (univ : Set Space)) by
        induction word with
        | nil => exact hu
        | cons i word ih => exact joint_scalar_partialDerivative_contDiffOn ih i) hf).continuousOn.mono
      (by intro z hz; exact ⟨hz.1, mem_univ _⟩))
    (by
      intro t ht x hx
      exact image_eq_zero_of_notMem_tsupport (fun hn =>
        hx (hsupport t ht (tsupport_wordDerivative_subset word _ hn))))
  refine ⟨B, fun t ht => ?_⟩
  simpa [Real.norm_eq_abs, sq_abs] using hB t ht

end EulerComparatorRecovery
