module

public import NavierStokes.R3.ComparisonSetup
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod
open ENNReal

@[expose] public section

/-!
# An integrable majorant for the paired commutator kernel

Hölder's inequality with exponents `4/3` and `4` controls each kernel
section. Pairing the resulting uniform bound with an `L¹` function also
proves integrability on the product space, so Fubini is applicable.
These results do not assume or construct a singular integral operator.
-/


noncomputable section


open MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.PairedKernelBound
open scoped ENNReal

open ProblemStatement Comparison

instance fourThirds_four_holder :
    HolderTriple (4 / 3 : ℝ≥0∞) 4 1 where
  inv_add_inv_eq_inv := by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [← one_div (4 : ℝ≥0∞)]
    rw [ENNReal.div_add_div_same]
    norm_num [ENNReal.div_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The real `L¹` comparison norm is the integral of the pointwise norm. -/
theorem lpNorm_one_eq_integral_norm {f : Space → E}
    (hf : AEStronglyMeasurable f volume) :
    comparisonLpNorm 1 f = ∫ x, ‖f x‖ := by
  rw [comparisonLpNorm, eLpNorm_one_eq_lintegral_enorm,
    integral_norm_eq_lintegral_enorm hf]

/-- Nonnegative constant factors pass through the real comparison norm. -/
theorem lpNorm_const_smul_of_nonneg {f : Space → E} {p}
    {D} (hD : 0 ≤ D) :
    comparisonLpNorm p (D • f ·) = D * comparisonLpNorm p f := by
  change (eLpNorm (D • f) p volume).toReal = D * (eLpNorm f p volume).toReal
  rw [eLpNorm_const_smul, toReal_mul]
  simp [Real.norm_eq_abs, abs_of_nonneg hD]

/-- Hölder provides both integrability and the estimate for vector-valued data. -/
theorem integrable_smul_and_integral_norm_le
    {k : Space → ℝ} {r : Space → E} (hk : MemLp k (4 / 3) volume)
    (hr : MemLp r 4 volume) :
    Integrable (fun y => k y • r y) volume ∧
      (∫ y, ‖k y • r y‖) ≤ comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  have hA : eLpNorm (fun y => k y • r y) 1 volume ≤
      eLpNorm k (4 / 3) volume * eLpNorm r 4 volume :=
    eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℝ) (p := 4 / 3) (q := 4) (r := 1)
      hr.aestronglyMeasurable hk.aestronglyMeasurable
  have hB : MemLp (fun y => k y • r y) 1 volume :=
    ⟨hk.aestronglyMeasurable.smul hr.aestronglyMeasurable,
      hA.trans_lt (mul_lt_top hk.eLpNorm_lt_top hr.eLpNorm_lt_top)⟩
  refine ⟨memLp_one_iff_integrable.1 hB, ?_⟩
  rw [← lpNorm_one_eq_integral_norm hB.aestronglyMeasurable]
  simpa [comparisonLpNorm, toReal_mul] using
    toReal_mono (mul_ne_top hk.eLpNorm_ne_top hr.eLpNorm_ne_top) hA

/-- Hölder for one section dominated by a translated `L^(4/3)` majorant. -/
theorem dominated_section_integrable_and_integral_norm_le
    {m k : Space → ℝ} {r : Space → E} x
    (hm : AEStronglyMeasurable m volume)
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hbound : ∀ᵐ y ∂volume, ‖m y‖ ≤ k (x - y)) :
    Integrable (fun y => m y • r y) volume ∧
      (∫ y, ‖m y • r y‖) ≤ comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  obtain ⟨hD, hB⟩ : MemLp m (4 / 3) volume ∧ comparisonLpNorm (4 / 3) m ≤ comparisonLpNorm (4 / 3) k := by
    have hA : eLpNorm m (4 / 3) volume ≤ eLpNorm k (4 / 3) volume := by
      calc
        eLpNorm m (4 / 3) volume ≤
            eLpNorm (fun y => k (x - y)) (4 / 3) volume :=
          eLpNorm_mono_ae_real hbound
        _ = eLpNorm k (4 / 3) volume :=
          eLpNorm_comp_measurePreserving hk.aestronglyMeasurable
            ((show MeasurePreserving (fun y => x - y) volume volume by
                have hF : MeasurePreserving (fun y : Space => -y) volume volume :=
                  (LinearIsometryEquiv.neg ℝ : Space ≃ₗᵢ[ℝ] Space).measurePreserving
                simpa [Function.comp_def, sub_eq_add_neg] using
                  (measurePreserving_add_left volume x).comp hF))
    exact ⟨⟨hm, hA.trans_lt hk.eLpNorm_lt_top⟩,
      toReal_mono hk.eLpNorm_ne_top hA⟩
  obtain ⟨hC, hE⟩ := integrable_smul_and_integral_norm_le hD hr
  exact ⟨hC, hE.trans (mul_le_mul_of_nonneg_right hB toReal_nonneg)⟩

/-- The single-section estimate with an explicit nonnegative constant. -/
theorem dominated_section_integrable_and_integral_norm_le_scaled
    {m k : Space → ℝ} {r : Space → E} {D} x
    (hm : AEStronglyMeasurable m volume)
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hD : 0 ≤ D) (hbound : ∀ᵐ y ∂volume, ‖m y‖ ≤ D * k (x - y)) :
    Integrable (fun y => m y • r y) volume ∧
      (∫ y, ‖m y • r y‖) ≤ D * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  obtain ⟨hC, hB⟩ := dominated_section_integrable_and_integral_norm_le
    x hm (hk.const_mul D) hr hbound
  refine ⟨hC, ?_⟩
  have hA : comparisonLpNorm (4 / 3) (D * k ·) = D * comparisonLpNorm (4 / 3) k :=
    lpNorm_const_smul_of_nonneg hD
  rwa [hA] at hB

/-- Each paired section is genuinely Bochner integrable, with a bound
independent of the outer variable. -/
theorem section_integrable_and_integral_norm_le
    {K : Space → Space → ℝ} {k} {r : Space → E}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hbound : ∀ x y, ‖K x y‖ ≤ k (x - y)) x :
    Integrable (fun y => K x y • r y) volume ∧
      (∫ y, ‖K x y • r y‖) ≤ comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := dominated_section_integrable_and_integral_norm_le x
    (hK.comp measurable_prodMk_left).aestronglyMeasurable hk hr
    (Filter.Eventually.of_forall (hbound x))

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Pairing with an `L¹` function proves integrability on the whole product
space, not just existence of the iterated Bochner integral. -/
theorem integrable_paired_kernel
    {K : Space → Space → ℝ} {k g : Space → ℝ} {r : Space → E}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hg : Integrable g volume) (hbound : ∀ x y, ‖K x y‖ ≤ k (x - y)) :
    Integrable (fun z => g z.1 • (K z.1 z.2 • r z.2))
      ((volume : Measure Space).prod volume) := by
  have hA : AEStronglyMeasurable
      (fun z => g z.1 • (K z.1 z.2 • r z.2))
      ((volume : Measure Space).prod volume) :=
    hg.aestronglyMeasurable.comp_fst.smul
      (hK.aestronglyMeasurable.smul hr.aestronglyMeasurable.comp_snd)
  apply (integrable_prod_iff hA).2
  constructor
  · refine Filter.Eventually.of_forall fun x => ?_
    exact memLp_one_iff_integrable.1
      ((memLp_one_iff_integrable.2
        (section_integrable_and_integral_norm_le hK hk hr hbound x).1).const_smul (g x))
  · refine (hg.norm.mul_const (comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r)).mono'
      hA.norm.integral_prod_right' ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    simpa [norm_smul, integral_const_mul] using
      mul_le_mul_of_nonneg_left
        (section_integrable_and_integral_norm_le hK hk hr hbound x).2 (norm_nonneg (g x))

/-- The outer integral in the paired expression is integrable. -/
theorem integrable_pairing
    {K : Space → Space → ℝ} {k g : Space → ℝ} {r : Space → E}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hg : Integrable g volume) (hbound : ∀ x y, ‖K x y‖ ≤ k (x - y)) :
    Integrable (fun x => g x • ∫ y, K x y • r y) volume := by
  simpa [integral_smul] using
    (integrable_paired_kernel hK hk hr hg hbound).integral_prod_left

/-- The paired kernel estimate for vector-valued data. In particular this
applies to complex test functions through their real scalar action. -/
theorem norm_paired_kernel_le
    {K : Space → Space → ℝ} {k g : Space → ℝ} {r : Space → E}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hg : Integrable g volume) (hbound : ∀ x y, ‖K x y‖ ≤ k (x - y)) :
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤
      comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  calc
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤ ∫ x, ‖g x • ∫ y, K x y • r y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g x‖ * (comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r) := by
      apply integral_mono_ae (integrable_pairing hK hk hr hg hbound).norm (hg.norm.mul_const _)
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm _).trans
          (section_integrable_and_integral_norm_le hK hk hr hbound x).2)
        (norm_nonneg (g x))
    _ = comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
      rw [integral_mul_const, ← lpNorm_one_eq_integral_norm hg.aestronglyMeasurable]
      exact (mul_assoc _ _ _).symm

/-- Explicit constants in the kernel bound pass through the pairing bound. -/
theorem norm_paired_kernel_le_scaled
    {K : Space → Space → ℝ} {k g : Space → ℝ} {r : Space → E} {D}
    (hK : Measurable (Function.uncurry K))
    (hk : MemLp k (4 / 3) volume) (hr : MemLp r 4 volume)
    (hg : Integrable g volume) (hD : 0 ≤ D)
    (hbound : ∀ x y, ‖K x y‖ ≤ D * k (x - y)) :
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤
      D * comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by
  have hA : comparisonLpNorm (4 / 3) (D * k ·) = D * comparisonLpNorm (4 / 3) k :=
    lpNorm_const_smul_of_nonneg hD
  calc
    ‖∫ x, g x • ∫ y, K x y • r y‖ ≤
        comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) (D * k ·) * comparisonLpNorm 4 r :=
      norm_paired_kernel_le hK (hk.const_mul D) hr hg hbound
    _ = D * comparisonLpNorm 1 g * comparisonLpNorm (4 / 3) k * comparisonLpNorm 4 r := by rw [hA]; ring

end NavierStokesR3.PairedKernelBound
