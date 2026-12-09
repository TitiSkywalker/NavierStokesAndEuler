module

public import NavierStokes.R3.WeightedSobolev
public import Aesop.BuiltinRules
public import Aesop.Main
public import Init.Core
public import Init.Data.Cast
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Preprocessing
open ENNReal

@[expose] public section

/-!
# Weighted tensor bounds for the localized pressure

The tensor difference is expanded around the reference velocity. Its two
cross terms use `L³` of that velocity and `L²` of the difference; the quadratic
term uses the cutoff interpolation estimate. All norms remain finite explicitly.
-/


noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace NavierStokesR3.LocalizedTensorBounds
open scoped ENNReal

open ProblemStatement Comparison

theorem six_fifths_ne_zero : (6 / 5 : ℝ≥0∞) ≠ 0 := by aesop

/-- Scalar Hölder with finite real-valued norms. -/
theorem scalar_product_bound {p q r} [HolderTriple p q r]
    {f g : Space → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (fun x => f x * g x) r volume ∧
      comparisonLpNorm r (fun x => f x * g x) ≤ comparisonLpNorm p f * comparisonLpNorm q g := by
  refine ⟨(hg.mul' hf : MemLp (fun x => f x * g x) r volume), ?_⟩
  simpa [comparisonLpNorm, toReal_mul] using
    toReal_mono (mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) (show eLpNorm (fun x => f x * g x) r volume ≤
      eLpNorm f p volume * eLpNorm g q volume by
        simpa using eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hf.1 hg.1
          (fun a b => a * b) 1
          (Eventually.of_forall fun x => by simp))

theorem continuous_component {f : Space → Space} (hf : Continuous f) i :
    Continuous (f · i) :=
  (continuous_apply i).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp hf)

theorem continuous_tensorDiff {u v} {t}
    (hu : Continuous (fun x => u (t, x))) (hv : Continuous (fun x => v (t, x)))
    i j : Continuous (tensorDiff u v t i j) :=
  ((continuous_component hu i).mul (continuous_component hu j)).sub
    ((continuous_component hv i).mul (continuous_component hv j))

/-- Compactness supplies finite weighted tensor norms without any growth
assumption on either velocity. -/
theorem weighted_tensorDiff_memLp {φ} {u v} {t}
    (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hu : Continuous (fun x => u (t, x))) (hv : Continuous (fun x => v (t, x)))
    i j p :
    MemLp (fun x => φ x ^ 2 * tensorDiff u v t i j x) p volume := ((hφ.pow 2).mul (continuous_tensorDiff hu hv i j)).memLp_of_hasCompactSupport (hs.comp_left (g := fun r => r ^ 2) (by norm_num) : HasCompactSupport (φ · ^ 2)).mul_right

/-- The weighted tensor estimate used by the localized pressure argument.
It has the same constant for every pair of indices. -/
theorem weighted_tensorDiff_bound {φ} {u v} {t}
    (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hu : Continuous (fun x => u (t, x))) (hv : Continuous (fun x => v (t, x)))
    (hw2 : MemLp (fun x => (u - v) (t, x)) 2 volume)
    (hu3 : MemLp (fun x => u (t, x)) 3 volume)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) i j :
    MemLp (fun x => φ x ^ 2 * tensorDiff u v t i j x) (6 / 5) volume ∧
      comparisonLpNorm (6 / 5) (fun x => φ x ^ 2 * tensorDiff u v t i j x) ≤
        comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (3 / 2 : ℝ) *
          cutoffL6 φ (u - v) t ^ (1 / 2 : ℝ) +
        2 * comparisonLpNorm 2 (fun x => (u - v) (t, x)) * comparisonLpNorm 3 (fun x => u (t, x)) := by
  let P : Space → ℝ := fun x => ‖u (t, x)‖ * ‖(u - v) (t, x)‖
  let Q : Space → ℝ := fun x => ‖φ x • (u - v) (t, x)‖ ^ 2
  obtain ⟨hP, hPb⟩ := (fun {u w : Space → Space}
      (hu : MemLp u 3 volume) (hw : MemLp w 2 volume) ↦ show MemLp (fun x => ‖u x‖ * ‖w x‖) (6 / 5) volume ∧
        comparisonLpNorm (6 / 5) (fun x => ‖u x‖ * ‖w x‖) ≤ comparisonLpNorm 3 u * comparisonLpNorm 2 w by
      let : HolderTriple (3 : ℝ≥0∞) 2 (6 / 5) := ⟨by
        apply (toReal_eq_toReal_iff' (by finiteness)
          (inv_ne_top.2 six_fifths_ne_zero)).1
        rw [toReal_add (by finiteness) (by finiteness)]
        norm_num⟩
      simpa [comparisonLpNorm, eLpNorm_norm] using scalar_product_bound (r := 6 / 5) hu.norm hw.norm) hu3 hw2
  have hA := WeightedSobolev.memLp_cutoff_pow_smul hφ hs (hu.sub hv)
    (by norm_num : (4 : ℕ) ≠ 0) 6
  obtain ⟨hQ, hQb⟩ := (fun {φ : Space → ℝ} {w : Space → Space}
      (hφm : AEStronglyMeasurable φ volume) (hφ0 : ∀ x, 0 ≤ φ x)
      (hw : MemLp w 2 volume)
      (hA : MemLp (fun x => φ x ^ 4 • w x) 6 volume) ↦ show MemLp (fun x => ‖φ x • w x‖ ^ 2) (6 / 5) volume ∧
        comparisonLpNorm (6 / 5) (fun x => ‖φ x • w x‖ ^ 2) ≤
          comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
            comparisonLpNorm 6 (fun x => φ x ^ 4 • w x) ^ (1 / 2 : ℝ) by
      obtain ⟨hC, hb⟩ := WeightedInterpolation.cutoff_interpolation_twelve_fifths
        hφm hφ0 hw hA
      let : HolderTriple (12 / 5 : ℝ≥0∞) (12 / 5) (6 / 5) := ⟨by
        have h12 := inv_ne_top.2 ((toReal_pos_iff.1 (by norm_num : 0 < (12 / 5 : ℝ≥0∞).toReal)).1.ne' : (12 / 5 : ℝ≥0∞) ≠ 0)
        apply (toReal_eq_toReal_iff' (add_ne_top.2 ⟨h12, h12⟩)
          (inv_ne_top.2 six_fifths_ne_zero)).1
        rw [toReal_add h12 h12]
        norm_num⟩
      obtain ⟨hE, hD⟩ := scalar_product_bound (r := 6 / 5) hC.norm hC.norm
      have hM := LpNormTools.lpNorm_nonneg 2 w
      have hB := LpNormTools.lpNorm_nonneg 6 (fun x => φ x ^ 4 • w x)
      refine ⟨(show MemLp (fun x => ‖φ x • w x‖ ^ 2) (6 / 5) volume by simpa [pow_two] using hE), (show comparisonLpNorm (6 / 5) (fun x => ‖φ x • w x‖ ^ 2) ≤
          comparisonLpNorm (12 / 5) (fun x => φ x • w x) ^ 2 by simpa [pow_two, comparisonLpNorm, eLpNorm_norm] using hD).trans ?_⟩
      calc
        comparisonLpNorm (12 / 5) (fun x => φ x • w x) ^ 2 ≤
            (comparisonLpNorm 2 w ^ (3 / 4 : ℝ) *
              comparisonLpNorm 6 (fun x => φ x ^ 4 • w x) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (LpNormTools.lpNorm_nonneg (12 / 5) (fun x => φ x • w x)) hb 2
        _ = comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
            comparisonLpNorm 6 (fun x => φ x ^ 4 • w x) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2,
            Real.mul_rpow (Real.rpow_nonneg hM _) (Real.rpow_nonneg hB _),
            ← Real.rpow_mul hM, ← Real.rpow_mul hB]
          norm_num) hφ.aestronglyMeasurable hφ0 hw2 hA
  change MemLp P (6 / 5) volume at hP
  change comparisonLpNorm (6 / 5) P ≤ _ at hPb
  change MemLp Q (6 / 5) volume at hQ
  change comparisonLpNorm (6 / 5) Q ≤ _ at hQb
  have h2P : MemLp ((2 : ℝ) • P ·) (6 / 5) volume := hP.const_smul (2 : ℝ)
  refine ⟨weighted_tensorDiff_memLp hφ hs hu hv i j (6 / 5), ?_⟩
  calc
    comparisonLpNorm (6 / 5) (fun x => φ x ^ 2 * tensorDiff u v t i j x) ≤
        comparisonLpNorm (6 / 5) (fun x => (2 : ℝ) • P x + Q x) := by
      apply LpNormTools.lpNorm_mono_of_norm_le (h2P.add hQ)
      intro x
      change ‖φ x ^ 2 * tensorDiff u v t i j x‖ ≤ ‖2 * P x + Q x‖
      rw [(show ‖2 * P x + Q x‖ = 2 * P x + Q x by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          dsimp [P]
          positivity)]
      exact (fun (u v : VelocityField) t (i j : Fin 3)
      x {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) ↦ show ‖s ^ 2 * tensorDiff u v t i j x‖ ≤
        2 * (‖u (t, x)‖ * ‖(u - v) (t, x)‖) + ‖s • (u - v) (t, x)‖ ^ 2 by
          let a := u (t, x)
          let w := (u - v) (t, x)
          calc
            ‖s ^ 2 * tensorDiff u v t i j x‖ = s ^ 2 * ‖tensorDiff u v t i j x‖ := by
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
            _ ≤ s ^ 2 * (2 * (‖a‖ * ‖w‖) + ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (show ‖tensorDiff u v t i j x‖ ≤ 2 * (‖a‖ * ‖w‖) + ‖w‖ ^ 2 by
                  rw [(fun (u v : VelocityField) t (i j : Fin 3) x ↦ show tensorDiff u v t i j x =
                      u (t, x) i * (u - v) (t, x) j +
                        (u - v) (t, x) i * u (t, x) j -
                        (u - v) (t, x) i * (u - v) (t, x) j by
                      change u (t, x) i * u (t, x) j - v (t, x) i * v (t, x) j =
                        u (t, x) i * (u (t, x) j - v (t, x) j) +
                          (u (t, x) i - v (t, x) i) * u (t, x) j -
                          (u (t, x) i - v (t, x) i) * (u (t, x) j - v (t, x) j)
                      ring)]
                  calc
                    ‖a i * w j + w i * a j - w i * w j‖ ≤
                        ‖a i * w j + w i * a j‖ + ‖w i * w j‖ := norm_sub_le _ _
                    _ ≤ (‖a i * w j‖ + ‖w i * a j‖) + ‖w i * w j‖ :=
                      add_le_add_left (norm_add_le _ _) _
                    _ ≤ (‖a‖ * ‖w‖ + ‖w‖ * ‖a‖) + ‖w‖ * ‖w‖ :=
                      add_le_add (add_le_add (show ‖a i * w j‖ ≤ ‖a‖ * ‖w‖ by
                          rw [norm_mul]
                          exact mul_le_mul (PiLp.norm_apply_le a i) (PiLp.norm_apply_le w j)
                            (norm_nonneg _) (norm_nonneg _)) (show ‖w i * a j‖ ≤ ‖w‖ * ‖a‖ by
                          rw [norm_mul]
                          exact mul_le_mul (PiLp.norm_apply_le w i) (PiLp.norm_apply_le a j)
                            (norm_nonneg _) (norm_nonneg _))) (show ‖w i * w j‖ ≤ ‖w‖ * ‖w‖ by
                          rw [norm_mul]
                          exact mul_le_mul (PiLp.norm_apply_le w i) (PiLp.norm_apply_le w j)
                            (norm_nonneg _) (norm_nonneg _))
                    _ = _ := by ring) (sq_nonneg s)
            _ ≤ 2 * (‖a‖ * ‖w‖) + ‖s • w‖ ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
              linarith [mul_nonneg (sub_nonneg.2 (pow_le_one₀ hs0 hs1 : s ^ 2 ≤ 1)) (mul_nonneg (norm_nonneg a) (norm_nonneg w))]) u v t i j x (hφ0 x) (hφ1 x)
    _ ≤ comparisonLpNorm (6 / 5) ((2 : ℝ) • P ·) + comparisonLpNorm (6 / 5) Q :=
      LpNormTools.lpNorm_add_le (by
        apply (toReal_le_toReal one_ne_top ((toReal_pos_iff.1 (by norm_num : 0 < (6 / 5 : ℝ≥0∞).toReal)).2.ne : (6 / 5 : ℝ≥0∞) ≠ ⊤)).1
        norm_num) h2P hQ
    _ = 2 * comparisonLpNorm (6 / 5) P + comparisonLpNorm (6 / 5) Q := by
      rw [LpNormTools.lpNorm_const_smul]
      norm_num
    _ ≤ _ := by
      change 2 * comparisonLpNorm (6 / 5) P + comparisonLpNorm (6 / 5) Q ≤
        comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (3 / 2 : ℝ) *
          comparisonLpNorm 6 (fun x => φ x ^ 4 • (u - v) (t, x)) ^ (1 / 2 : ℝ) +
        2 * comparisonLpNorm 2 (fun x => (u - v) (t, x)) * comparisonLpNorm 3 (fun x => u (t, x))
      linarith

end NavierStokesR3.LocalizedTensorBounds
