module

public import NavierStokes.R3.CompactTimeIntegral
public import NavierStokes.R3.ComparisonCutoffs
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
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
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Group.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.UniformSpace.UniformApproximation
open Complex

@[expose] public section

/-!
# Weak time continuity from uniform spatial `L¹` bounds

A jointly continuous scalar field with uniformly bounded spatial `L¹` norm
has continuous pairings with every continuous test vanishing at infinity.
Only the test is approximated by compactly supported functions; no support or
derivative bound is imposed on the field.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty

namespace NavierStokesR3.WeakTimeContinuity
open scoped Topology ZeroAtInfty

open ProblemStatement ComparisonCutoffs

/-- A test function vanishing at infinity is bounded. -/
theorem exists_test_bound {ψ : Space → ℂ} (hψ : Continuous ψ)
    (hψzero : Tendsto ψ (cocompact Space) (𝓝 0)) :
    ∃ C, ∀ x, ‖ψ x‖ ≤ C := by
  let ψ₀ : C₀(Space, ℂ) :=
    { toFun := ψ, continuous_toFun := hψ, zero_at_infty' := hψzero }
  obtain ⟨C, hC⟩ := ψ₀.isBounded_range.exists_norm_le
  exact ⟨C, fun x => hC (ψ x) ⟨x, rfl⟩⟩

/-- Pairing an `L¹` scalar field with a bounded continuous complex test is
integrable. -/
theorem integrable_pairing_of_bounded {f : Space → ℝ} (hf : Integrable f volume)
    {ψ} (hψ : Continuous ψ) (hbound : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun x => (f x : ℂ) * ψ x) volume := by
  obtain ⟨C, hC⟩ := hbound
  simpa only [mul_comm] using! (hf.ofReal : Integrable (fun x => (f x : ℂ)) volume).bdd_mul hψ.aestronglyMeasurable (Eventually.of_forall hC)

/-- The original, untruncated pairing is a genuine Bochner integral. -/
theorem integrable_pairing {f : Space → ℝ} (hf : Integrable f volume)
    {ψ} (hψ : Continuous ψ)
    (hψzero : Tendsto ψ (cocompact Space) (𝓝 0)) :
    Integrable (fun x => (f x : ℂ) * ψ x) volume := by grind [integrable_pairing_of_bounded, exists_test_bound]

/-- The compact approximation to the spatial test. -/
def cutoffTest (R : ℝ) (ψ : Space → ℂ) (x : Space) : ℂ :=
  (cutoff R x : ℂ) * ψ x

theorem cutoffTest_continuous {ψ} (hψ : Continuous ψ) R :
    Continuous (cutoffTest R ψ) :=
  (continuous_ofReal.comp (cutoff_smooth R).continuous).mul hψ

/-- The compact approximations converge uniformly on all of space. -/
theorem tendstoUniformly_cutoffTest {ψ} (hψ : Continuous ψ)
    (hψzero : Tendsto ψ (cocompact Space) (𝓝 0)) :
    TendstoUniformly (fun R => cutoffTest R ψ) ψ atTop := by
  let ψ₀ : C₀(Space, ℂ) :=
    { toFun := ψ, continuous_toFun := hψ, zero_at_infty' := hψzero }
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  obtain ⟨A, hA⟩ := ZeroAtInftyContinuousMapClass.norm_le ψ₀ ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop A] with R hR hAR
  intro x
  rw [dist_eq_norm]
  by_cases hx : ‖x‖ ≤ R
  · simp [cutoffTest, cutoff_eq_one hR hx, ofReal_one, one_mul,
      sub_self, norm_zero]
    exact hε
  · exact ((fun R ψ x ↦ show ‖ψ x - cutoffTest R ψ x‖ ≤ ‖ψ x‖ by
      rw [(show ψ x - cutoffTest R ψ x = ((1 - cutoff R x : ℝ) : ℂ) * ψ x by
          simp [cutoffTest, ofReal_sub, ofReal_one]
          ring), norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 (cutoff_le_one R x))]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [cutoff_nonneg R x])) R ψ x).trans_lt
      (hA x (lt_of_le_of_lt hAR (lt_of_not_ge hx)))

/-- Uniform spatial `L¹` bounds upgrade compact-test continuity to continuity
for every continuous test vanishing at infinity. -/
theorem continuousOn_pairing {s} {g : SpaceTime → ℝ} {M}
    (hg : ContinuousOn g (s ×ˢ univ))
    (hints : ∀ t ∈ s, Integrable (fun x : Space => g (t, x)) volume)
    (hbound : ∀ t ∈ s, (∫ x : Space, ‖g (t, x)‖) ≤ M)
    {ψ} (hψ : Continuous ψ)
    (hψzero : Tendsto ψ (cocompact Space) (𝓝 0)) :
    ContinuousOn (fun t => ∫ x : Space, (g (t, x) : ℂ) * ψ x) s := by
  exact (show TendstoUniformlyOn
      (fun R => fun t => ∫ x, (g (t, x) : ℂ) * cutoffTest R ψ x)
      (fun t => ∫ x, (g (t, x) : ℂ) * ψ x) atTop s by
      apply Metric.tendstoUniformlyOn_iff.2
      intro ε hε
      have hA : 0 < max M 0 + 1 := by positivity
      have hδ : 0 < ε / (max M 0 + 1) := div_pos hε hA
      filter_upwards [Metric.tendstoUniformly_iff.1 (tendstoUniformly_cutoffTest hψ hψzero) (ε / (max M 0 + 1)) hδ]
        with R hR
      intro t ht
      calc
        dist (∫ x, (g (t, x) : ℂ) * ψ x)
            (∫ x, (g (t, x) : ℂ) * cutoffTest R ψ x)
            ≤ ε / (max M 0 + 1) * ∫ x, ‖g (t, x)‖ := by
          simpa [dist_eq_norm] using ((fun {f : Space → ℝ} (hf : Integrable f volume)
              {ψ φ : Space → ℂ}
              (hψ : Integrable (fun x : Space => (f x : ℂ) * ψ x) volume)
              (hφ : Integrable (fun x : Space => (f x : ℂ) * φ x) volume)
              {ε : ℝ} (hB : ∀ x : Space, ‖ψ x - φ x‖ ≤ ε) ↦ show ‖(∫ x, (f x : ℂ) * ψ x) - (∫ x, (f x : ℂ) * φ x)‖ ≤
                ε * ∫ x, ‖f x‖ by
                rw [← integral_sub hψ hφ]
                calc
                  ‖∫ x, (f x : ℂ) * ψ x - (f x : ℂ) * φ x‖
                      ≤ ∫ x, ε * ‖f x‖ := by
                    apply norm_integral_le_of_norm_le (hf.norm.const_mul ε)
                    apply ae_of_all
                    intro x
                    rw [← mul_sub, norm_mul, norm_real]
                    exact (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)).trans_eq (mul_comm _ _)
                  _ = ε * ∫ x, ‖f x‖ := integral_const_mul _ _) (hints t ht)
              (integrable_pairing (hints t ht) hψ hψzero)
              ((fun {f : Space → ℝ} (hf : Integrable f volume)
              {ψ : Space → ℂ} (hψ : Continuous ψ)
              (hψzero : Tendsto ψ (cocompact Space) (𝓝 0)) R ↦ show Integrable (fun x => (f x : ℂ) * cutoffTest R ψ x) volume by
                  obtain ⟨C, hC⟩ := exists_test_bound hψ hψzero
                  exact integrable_pairing_of_bounded hf (cutoffTest_continuous hψ R)
                    ⟨C, fun x => ((fun R ψ x ↦ show ‖cutoffTest R ψ x‖ ≤ ‖ψ x‖ by
                        simp [cutoffTest, norm_mul, norm_real, Real.norm_eq_abs,
                          abs_of_nonneg (cutoff_nonneg R x)]
                        exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one R x)) R ψ x).trans (hC x)⟩) (hints t ht) hψ hψzero R)
              (fun x => (show ‖ψ x - cutoffTest R ψ x‖ < ε / (max M 0 + 1) by
                simpa [dist_eq_norm] using hR x).le))
        _ ≤ ε / (max M 0 + 1) * max M 0 :=
          mul_le_mul_of_nonneg_left ((hbound t ht).trans (le_max_left _ _)) hδ.le
        _ < ε / (max M 0 + 1) * (max M 0 + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) hδ
        _ = ε := div_mul_cancel₀ ε hA.ne').continuousOn ((eventually_gt_atTop (0 : ℝ)).mono
    (fun _ hR => (fun {s : Set ℝ} {g : SpaceTime → ℝ}
      (hg : ContinuousOn g (s ×ˢ univ)) {ψ : Space → ℂ} (hψ : Continuous ψ)
      {R : ℝ} (hR : 0 < R) ↦ show ContinuousOn (fun t => ∫ x, (g (t, x) : ℂ) * cutoffTest R ψ x) s by
        apply CompactTimeIntegral.continuousOn_integral
          (F := fun z => (g z : ℂ) * cutoffTest R ψ z.2)
          (isCompact_closedBall (0 : Space) (2 * R))
        · exact (continuous_ofReal.comp_continuousOn hg).mul
            ((cutoffTest_continuous hψ R).comp continuous_snd).continuousOn
        · intro t _ x hx
          simp [cutoffTest, cutoff_eq_zero hR (show 2 * R ≤ ‖x‖ by
              have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
              exact (lt_of_not_ge this).le), ofReal_zero, zero_mul, mul_zero]) hg hψ hR)).frequently

end NavierStokesR3.WeakTimeContinuity
