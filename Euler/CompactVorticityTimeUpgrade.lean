module

public import Euler.WeakHilbertODE
public import Euler.WeakTimeContinuity
public import Euler.DevelopmentBridge
public import Euler.OrdinaryEulerClassicalClass
public import Aesop.BuiltinRules
public import Init.Classical
public import Init.Coe
public import Init.Core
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
public import Euler.OrdinaryAdvectionLimit
public import Euler.OrdinaryCauchyInterpolation

@[expose] public section

/-!
# Time regularity from the projected weak equation

Uniform bounds for the genuine spatial Sobolev norms upgrade strong `L²`
continuity to continuity of every spatial jet. This is the interpolation
step in the Comparator bridge. In particular, its higher Sobolev
continuity conclusion is not assumed in any of its hypotheses.
-/

noncomputable section


namespace Euler.ComparatorBridge

open Set Filter MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerOrdinarySobolev
  EulerSmoothSobolev Finset
open scoped ContDiff Topology NNReal

/-- A recovered smooth-`L²` representative inherits the Comparator's weak
time continuity. No continuity of its higher derivatives is used here. -/
theorem comparator_weak_pairings_continuous
    {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessR3 u₀ v p) {T}
    (A : Icc (0 : ℝ) T → SmoothL2Field Space)
    (hA : ∀ t, (A t).field = (v · (t : ℝ))) (φ : L2) :
    Continuous (fun t => inner ℝ φ (A t).toLp) := by
  let ι : Icc (0 : ℝ) T → Ici (0 : ℝ) := fun t => ⟨t, t.property.1⟩
  have hi : Continuous ι := continuous_subtype_val.subtype_mk _
  simpa [Function.comp_def, ← (fun t ↦ show (A t).toLp = h.velocityLp (ι t) by
      apply Lp.ext
      filter_upwards [(A t).toLp_ae,
        (h.velocity_memLp (t : ℝ) t.property.1).coeFn_toLp] with x hx hy
      exact hx.trans ((congrFun (hA t) x).trans hy.symm))] using (h.velocityLp_weakly_continuous φ).comp hi

/-- The Comparator's classical divergence constraint gives the genuine
Hilbert-space solenoidal constraint on every recovered velocity slice. -/
theorem comparator_velocity_mem_solenoidal
    {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessR3 u₀ v p) {T}
    (A : Icc (0 : ℝ) T → SmoothL2Field Space)
    (hA : ∀ t, (A t).field = (v · (t : ℝ))) t :
    (A t).toLp ∈ solenoidalSpace := by
  apply smooth_mem_solenoidal (A t).field (A t).smooth (A t).memLp
  intro x
  rw [hA t]
  exact h.div_free x t t.property.1

/-- Per-order jet bounds give the finite tensor bounds used below. -/
theorem tensorNorm_uniform_of_jetLp_uniform
    {K : Type*} (A : K → SmoothL2Field Space)
    (hb : ∀ n, ∃ M, ∀ t, ‖(A t).jetLp n‖ ≤ M) :
    ∀ q, ∃ M, ∀ t, tensorNorm q (A t) ≤ M := by
  intro q
  refine ⟨∑ n ∈ Finset.range (q + 1), (hb n).choose, ?_⟩
  intro t
  exact sum_le_sum (fun n _ => (hb n).choose_spec t)

/-- Uniform spatial bounds supply a uniform bound for the projected
right-hand side even before strong time continuity has been established. -/
theorem projectedRhs_uniform_bound
    {K : Type*} (A : K → SmoothL2Field Space)
    (hb : ∃ M, ∀ t, tensorNorm 2 (A t) ≤ M) :
    ∃ C : ℝ≥0, ∀ t, ‖(projectedRhs (A t)).toLp‖ ≤ C := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨⟨39 * smoothEmbeddingConstant * M ^ 2, ?_⟩, ?_⟩
  · simp [mul_nonneg, smoothEmbeddingConstant_nonneg, sq_nonneg]
  · intro t
    exact (fun A M (hM : tensorNorm 2 A ≤ M) ↦ show ‖(projectedRhs A).toLp‖ ≤ 39 * smoothEmbeddingConstant * M ^ 2 by
        have hw : WordBound 2 M A := fun n hn w =>
          (wordBound_tensorNorm 2 A n hn w).trans hM
        simp only [projectedRhs_toLp, norm_neg]
        apply (solenoidalProjection_apply_norm_le _).trans
        apply (advection_norm_velocity A A ((13 * smoothEmbeddingConstant) * M)
          (wordBound_pointwise hw)).trans
        exact (mul_le_mul_of_nonneg_left
          (wordBound_derivative hw (by norm_num : 1 ≤ 2)) (mul_nonneg (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg) ((tensorNorm_nonneg 2 A).trans hM : 0 ≤ M) : 0 ≤ (13 * smoothEmbeddingConstant) * M)).trans_eq (by ring)) (A t) M (hM t)

/-- A projected Euler equation tested against a dense family is enough to
recover the development's full scalar-pressure class. The hypotheses require
only weak time continuity and uniform spatial bounds; both strong `L²` time
regularity and continuity of every higher spatial Sobolev norm are proved. -/
theorem isSmoothScalarEuler_of_weak_projectedEquation
    {T : ℝ} (hT : 0 < T) (A : Icc (0 : ℝ) T → SmoothL2Field Space)
    (hs : ∀ t, (A t).toLp ∈ solenoidalSpace)
    (hb : ∀ q, ∃ M, ∀ t, tensorNorm q (A t) ≤ M)
    (D : Set solenoidalSpace) (hD : Dense D)
    (hc : ∀ φ ∈ D, Continuous (fun t => inner ℝ (φ : L2) (A t).toLp))
    (hd : ∀ φ ∈ D, ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => inner ℝ (φ : L2) (A (projIcc 0 T hT.le r)).toLp)
        (inner ℝ (φ : L2) (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp) t) :
    IsSmoothScalarEuler (hT := hT.le) A := by
  let u : ℝ → solenoidalSpace := fun r =>
    ⟨(A (projIcc 0 T hT.le r)).toLp, hs _⟩
  let b : ℝ → solenoidalSpace := fun r =>
    ⟨(projectedRhs (A (projIcc 0 T hT.le r))).toLp, (fun t ↦ show (projectedRhs (A t)).toLp ∈ solenoidalSpace by
        rw [projectedRhs_toLp]
        exact solenoidalSpace.neg_mem (solenoidalProjection_mem _)) _⟩
  have huc : ∀ φ ∈ D, ContinuousOn (fun r => inner ℝ φ (u r)) (Icc 0 T) := by
    intro φ hφ
    exact ((hc φ hφ).comp continuous_projIcc).continuousOn
  have hud : ∀ φ ∈ D, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun r => inner ℝ φ (u r)) (inner ℝ φ (b t)) t := by
    intro φ hφ t ht
    change HasDerivAt
      (fun r => inner ℝ (φ : L2) (A (projIcc 0 T hT.le r)).toLp)
      (inner ℝ (φ : L2) (projectedRhs (A (projIcc 0 T hT.le t))).toLp) t
    simp only [projIcc_of_mem hT.le ⟨ht.1.le, ht.2.le⟩]
    exact hd φ hφ t ht
  obtain ⟨C, hC⟩ := projectedRhs_uniform_bound A (hb 2)
  have h0 : Continuous (fun t => (A t).toLp) := by
    apply (continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.1 (WeakHilbertODE.lipschitzOnWith_of_dense_weak_equation hD hT C huc hud
        (fun t _ => hC (projIcc 0 T hT.le t)) : LipschitzOnWith C u (Icc 0 T)).continuousOn : Continuous (fun t : Icc (0 : ℝ) T => u t))).congr
    intro t
    change (A (projIcc 0 T hT.le (t : ℝ))).toLp = (A t).toLp
    rw [projIcc_of_mem hT.le t.property]
  have hA := (fun {K : Type} [TopologicalSpace K] (A : K → SmoothL2Field Space)
      (h0 : Continuous (fun t => (A t).toLp))
      (hb : ∀ q : ℕ, ∃ M : ℝ, ∀ t, tensorNorm q (A t) ≤ M) ↦ show ∀ q, Continuous (fun t => (A t).jetLp q) by
      intro q
      apply continuous_iff_continuousAt.2
      intro s
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      obtain ⟨M, hM⟩ := hb (2 * q)
      apply squeeze_zero (fun _ => norm_nonneg _) (fun t ↦ show ‖(A t).jetLp q - (A s).jetLp q‖ ≤
          wordCount q * Real.sqrt (‖(A t).toLp - (A s).toLp‖ * (M + M)) by
          rw [← jetLp_fieldSub]
          exact ((fun A q ↦ show ‖A.jetLp q‖ ≤ tensorNorm q A by
              exact single_le_sum (fun n _ => norm_nonneg (A.jetLp n))
                (Finset.mem_range.2 (Nat.lt_succ_self q))) (fieldSub (A t) (A s)) q).trans
            (by simpa [toLp_fieldSub] using
              tensorNorm_interpolate_zero (fieldSub (A t) (A s)) q (M + M) ((fun t ↦ show WordBound (2 * q) (M + M) (fieldSub (A t) (A s)) by
                  intro n hn w
                  apply (wordBound_tensorNorm (2 * q) (fieldSub (A t) (A s)) n hn w).trans
                  exact ((fun (A B : SmoothL2Field Space) q ↦ show tensorNorm q (fieldSub A B) ≤ tensorNorm q A + tensorNorm q B by
                      simp [tensorNorm, jetLp_fieldSub, ← sum_add_distrib]
                      exact sum_le_sum (fun n _ => norm_sub_le _ _)) (A t) (A s) (2 * q)).trans
                    (add_le_add (hM t) (hM s))) t)))
      simpa [zero_mul, Real.sqrt_zero, mul_zero] using
        (((tendsto_iff_norm_sub_tendsto_zero.1 h0.continuousAt : Tendsto (fun t => ‖(A t).toLp - (A s).toLp‖) (𝓝 s) (𝓝 0)).mul_const (M + M)).sqrt.const_mul (wordCount q))) A h0 hb
  apply (scalarEuler_iff_projected A).2
  refine ⟨hA, hs, ?_⟩
  intro t ht
  have h := solenoidalSpace.subtypeL.hasFDerivAt.comp_hasDerivAt t (WeakHilbertODE.hasDerivAt_of_dense_weak_equation
      hD huc (show Continuous b by
          apply Continuous.subtype_mk
          exact (continuous_toLp (fun t => projectedRhs (A t))
            (projectedRhs_continuous A hA 0)).comp continuous_projIcc).continuousOn hud ht)
  change HasDerivAt (fun r => (A (projIcc 0 T hT.le r)).toLp)
    (projectedRhs (A (projIcc 0 T hT.le t))).toLp t at h
  simp only [projIcc_of_mem hT.le ⟨ht.1.le, ht.2.le⟩] at h
  exact h

end Euler.ComparatorBridge
