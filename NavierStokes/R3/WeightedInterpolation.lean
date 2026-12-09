module

public import NavierStokes.R3.ComparisonSetup
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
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
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
open Real

@[expose] public section

/-!
# Interpolation for the comparison cutoff weights

These estimates interpolate the unweighted `L²` norm of a vector field with the
`L⁶` norm after multiplication by the fourth power of a cutoff. They use only
measurability and finite endpoint norms. In fact, the interpolation identities
only require a nonnegative weight; an upper bound of one is unnecessary.
-/


noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.WeightedInterpolation
open scoped ENNReal

open ProblemStatement Comparison

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Hölder interpolation for a function dominated by a product of powers.
The arithmetic assumptions are on real exponents, so rational specializations
can be discharged by `norm_num`. -/
theorem eLpNorm_le_rpow_mul
    {f : Space → E} {g : Space → F} {h : Space → G}
    {p q r} {a b}
    (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hp : 0 < p.toReal) (hq : 0 < q.toReal) (hr : 0 < r.toReal)
    (ha : 0 < a) (hb : 0 < b)
    (hra : r.toReal < p.toReal / a)
    (hab : 1 / r.toReal = 1 / (p.toReal / a) + 1 / (q.toReal / b))
    (hh : ∀ᵐ x ∂volume, ‖h x‖ ≤ ‖f x‖ ^ a * ‖g x‖ ^ b) :
    eLpNorm h r volume ≤ eLpNorm f p volume ^ a * eLpNorm g q volume ^ b := by
  obtain ⟨hp0, hpt⟩ := ENNReal.toReal_pos_iff.1 hp
  obtain ⟨hq0, hqt⟩ := ENNReal.toReal_pos_iff.1 hq
  obtain ⟨hr0, hrt⟩ := ENNReal.toReal_pos_iff.1 hr
  rw [eLpNorm_eq_eLpNorm' hr0.ne' hrt.ne,
    eLpNorm_eq_eLpNorm' hp0.ne' hpt.ne,
    eLpNorm_eq_eLpNorm' hq0.ne' hqt.ne]
  calc
    eLpNorm' h r.toReal volume ≤
        eLpNorm' (fun x => ‖f x‖ ^ a * ‖g x‖ ^ b) r.toReal volume := by
      apply eLpNorm'_mono_ae hr.le
      filter_upwards [hh] with x hx
      simpa only [norm_eq_abs, abs_of_nonneg
        (mul_nonneg (rpow_nonneg (norm_nonneg _) _)
          (rpow_nonneg (norm_nonneg _) _))] using hx
    _ ≤ eLpNorm' (‖f ·‖ ^ a) (p.toReal / a) volume *
        eLpNorm' (‖g ·‖ ^ b) (q.toReal / b) volume := by
      simpa using eLpNorm'_le_eLpNorm'_mul_eLpNorm'
        (hf.norm.aemeasurable.pow_const a).aestronglyMeasurable
        (hg.norm.aemeasurable.pow_const b).aestronglyMeasurable
        (fun x y => x * y) 1
        (Filter.Eventually.of_forall fun x => by simp [nnnorm_mul])
        hr hra hab
    _ = eLpNorm' f p.toReal volume ^ a * eLpNorm' g q.toReal volume ^ b := by
      rw [eLpNorm'_norm_rpow _ _ _ ha, eLpNorm'_norm_rpow _ _ _ hb,
        div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']

/-- The preceding estimate also proves membership at the interpolated exponent
and permits passage to the real-valued comparison norm. -/
theorem memLp_and_lpNorm_le_rpow_mul
    {f : Space → E} {g : Space → F} {h : Space → G}
    {p q r} {a b}
    (hf : MemLp f p volume) (hg : MemLp g q volume)
    (hhm : AEStronglyMeasurable h volume)
    (hp : 0 < p.toReal) (hq : 0 < q.toReal) (hr : 0 < r.toReal)
    (ha : 0 < a) (hb : 0 < b)
    (hra : r.toReal < p.toReal / a)
    (hab : 1 / r.toReal = 1 / (p.toReal / a) + 1 / (q.toReal / b))
    (hh : ∀ᵐ x ∂volume, ‖h x‖ ≤ ‖f x‖ ^ a * ‖g x‖ ^ b) :
    MemLp h r volume ∧ comparisonLpNorm r h ≤ comparisonLpNorm p f ^ a * comparisonLpNorm q g ^ b := by
  have hB := eLpNorm_le_rpow_mul hf.1 hg.1 hp hq hr ha hb hra hab hh
  have hA : eLpNorm f p volume ^ a * eLpNorm g q volume ^ b < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ha.le hf.eLpNorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hb.le hg.eLpNorm_ne_top)
  refine ⟨⟨hhm, hB.trans_lt hA⟩, ?_⟩
  simpa [comparisonLpNorm, ENNReal.toReal_mul, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono hA.ne hB

/-- The real-valued seminorm is nonnegative. -/
theorem lpNorm_nonneg p (f : Space → E) : 0 ≤ comparisonLpNorm p f :=
  ENNReal.toReal_nonneg

variable [NormedSpace ℝ E]

/-- A generic cutoff interpolation theorem with explicit exponent arithmetic. -/
theorem cutoff_interpolation
    {φ : Space → ℝ} {w : Space → E} {k : ℕ} {r}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x => (φ x ^ 4) • w x) 6 volume)
    (hr : 0 < r.toReal)
    (ha : 0 < 1 - (k : ℝ) / 4) (hb : 0 < (k : ℝ) / 4)
    (hra : r.toReal < 2 / (1 - (k : ℝ) / 4))
    (hab : 1 / r.toReal =
      1 / (2 / (1 - (k : ℝ) / 4)) + 1 / (6 / ((k : ℝ) / 4))) :
    MemLp (fun x => (φ x ^ k) • w x) r volume ∧
      comparisonLpNorm r (fun x => (φ x ^ k) • w x) ≤
        comparisonLpNorm 2 w ^ (1 - (k : ℝ) / 4) *
          comparisonLpNorm 6 (fun x => (φ x ^ 4) • w x) ^ ((k : ℝ) / 4) := by
  apply memLp_and_lpNorm_le_rpow_mul hw hweighted ((hφm.pow k).smul hw.1)
      (by norm_num) (by norm_num) hr ha hb
  · exact hra
  · exact hab
  · exact Filter.Eventually.of_forall fun x => ((fun {φ : ℝ} hφ w ↦ show ‖(φ ^ k) • w‖ =
   ‖w‖ ^ (1 - (k : ℝ) / 4) * ‖(φ ^ 4) • w‖ ^ ((k : ℝ) / 4) by
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs,
        abs_of_nonneg (pow_nonneg hφ k), abs_of_nonneg (pow_nonneg hφ 4),
        mul_rpow (pow_nonneg hφ 4) (norm_nonneg w), (fun {x : ℝ} hx (k : ℕ) ↦ show (x ^ 4) ^ ((k : ℝ) / 4) = x ^ k by
            rw [← rpow_natCast x 4, ← rpow_natCast x k, ← rpow_mul hx]
            congr 1
            push_cast
            ring) hφ]
      calc
        φ ^ k * ‖w‖ = φ ^ k *
            (‖w‖ ^ (1 - (k : ℝ) / 4) * ‖w‖ ^ ((k : ℝ) / 4)) := by rw [(show ‖w‖ ^ (1 - (k : ℝ) / 4) * ‖w‖ ^ ((k : ℝ) / 4) = ‖w‖ by
                rw [← rpow_add' (norm_nonneg w) (by ring_nf; exact one_ne_zero)]
                simp)]
        _ = _ := by ring) (hφ x) (w x)).le

/-- `φ w` belongs to `L^(12/5)` with the exact endpoint interpolation bound. -/
theorem cutoff_interpolation_twelve_fifths
    {φ : Space → ℝ} {w : Space → E}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x => (φ x ^ 4) • w x) 6 volume) :
    MemLp (fun x => φ x • w x) (12 / 5) volume ∧
      comparisonLpNorm (12 / 5) (fun x => φ x • w x) ≤
        comparisonLpNorm 2 w ^ (3 / 4 : ℝ) *
          comparisonLpNorm 6 (fun x => (φ x ^ 4) • w x) ^ (1 / 4 : ℝ) := by
  convert! cutoff_interpolation (k := 1) (r := 12 / 5)
    hφm hφ hw hweighted (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  · norm_num
  · norm_num

/-- `φ² w` belongs to `L³` with the exact endpoint interpolation bound. -/
theorem cutoff_interpolation_three
    {φ : Space → ℝ} {w : Space → E}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x => (φ x ^ 4) • w x) 6 volume) :
    MemLp (fun x => (φ x ^ 2) • w x) 3 volume ∧
      comparisonLpNorm 3 (fun x => (φ x ^ 2) • w x) ≤
        comparisonLpNorm 2 w ^ (1 / 2 : ℝ) *
          comparisonLpNorm 6 (fun x => (φ x ^ 4) • w x) ^ (1 / 2 : ℝ) := by
  convert! cutoff_interpolation (k := 2) (r := 3)
    hφm hφ hw hweighted (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  norm_num

/-- `φ³ w` belongs to `L⁴` with the exact endpoint interpolation bound. -/
theorem cutoff_interpolation_four
    {φ : Space → ℝ} {w : Space → E}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x => (φ x ^ 4) • w x) 6 volume) :
    MemLp (fun x => (φ x ^ 3) • w x) 4 volume ∧
      comparisonLpNorm 4 (fun x => (φ x ^ 3) • w x) ≤
        comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
          comparisonLpNorm 6 (fun x => (φ x ^ 4) • w x) ^ (3 / 4 : ℝ) := by
  convert! cutoff_interpolation (k := 3) (r := 4)
    hφm hφ hw hweighted (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  norm_num

/-- The weighted cubic transport integrand is integrable and controlled by the
two endpoint norms. -/
theorem cutoff_transport_bound
    {φ} {w : Space → E}
    (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, 0 ≤ φ x)
    (hw : MemLp w 2 volume)
    (hweighted : MemLp (fun x => (φ x ^ 4) • w x) 6 volume) :
    Integrable (fun x => φ x ^ 6 * ‖w x‖ ^ 3) volume ∧
      (∫ x, φ x ^ 6 * ‖w x‖ ^ 3) ≤
        comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
          comparisonLpNorm 6 (fun x => (φ x ^ 4) • w x) ^ (3 / 2 : ℝ) := by
  obtain ⟨hC, hB⟩ := cutoff_interpolation_three hφm hφ hw hweighted
  have hid (x : Space) :
      ‖(φ x ^ 2) • w x‖ ^ (3 : ℝ) = φ x ^ 6 * ‖w x‖ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast,
      norm_smul, norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  refine ⟨(show Integrable (fun x => φ x ^ 6 * ‖w x‖ ^ 3) volume by
      exact (hC.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Filter.Eventually.of_forall fun x => hid x)), ?_⟩
  calc
    (∫ x, φ x ^ 6 * ‖w x‖ ^ 3) =
        (∫ x, ‖(φ x ^ 2) • w x‖ ^ (3 : ℝ)) := integral_congr_ae (Filter.Eventually.of_forall fun x => (hid x).symm)
    _ = comparisonLpNorm 3 (fun x => (φ x ^ 2) • w x) ^ (3 : ℝ) := by
      simpa using (fun {f : Space → E} {p : ℝ≥0∞} hp (hf : MemLp f p volume) ↦ show (∫ x, ‖f x‖ ^ p.toReal) = comparisonLpNorm p f ^ p.toReal by
          obtain ⟨hp0, hpt⟩ := ENNReal.toReal_pos_iff.1 hp
          have hA : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal :=
            integral_nonneg fun x => rpow_nonneg (norm_nonneg _) _
          rw [comparisonLpNorm, hf.eLpNorm_eq_integral_rpow_norm hp0.ne' hpt.ne,
            ENNReal.toReal_ofReal (rpow_nonneg hA _),
            ← rpow_mul hA, inv_mul_cancel₀ hp.ne', rpow_one]) (by norm_num) hC
    _ ≤ (comparisonLpNorm 2 w ^ (1 / 2 : ℝ) *
        comparisonLpNorm 6 (fun x => (φ x ^ 4) • w x) ^ (1 / 2 : ℝ)) ^ (3 : ℝ) :=
      rpow_le_rpow (lpNorm_nonneg _ _) hB (by norm_num)
    _ = comparisonLpNorm 2 w ^ (3 / 2 : ℝ) *
        comparisonLpNorm 6 (fun x => (φ x ^ 4) • w x) ^ (3 / 2 : ℝ) := by
      rw [mul_rpow (rpow_nonneg (lpNorm_nonneg _ _) _)
          (rpow_nonneg (lpNorm_nonneg _ _) _),
        ← rpow_mul (lpNorm_nonneg _ _), ← rpow_mul (lpNorm_nonneg _ _)]
      norm_num

end NavierStokesR3.WeightedInterpolation
