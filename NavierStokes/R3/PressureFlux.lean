module

public import NavierStokes.R3.LocalizedTensorBounds
public import NavierStokes.R3.PressureFluxTest
public import NavierStokes.R3.ActualPressureFlux
public import NavierStokes.R3.HeatKernelCommutator
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import NavierStokes.R3.PressureRecoveryHelpers
public import NavierStokes.R3.RieszTestOperators
open Complex

@[expose] public section

/-!
# Canonical pressure flux

The pressure is paired with compact smooth tests through its canonical Riesz
functional. Every integral used to split the weighted pairing is shown to be
integrable before its norm is estimated.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology BigOperators

namespace NavierStokesR3.PressureFlux
open scoped ContDiff ENNReal Topology BigOperators

open ProblemStatement Comparison

theorem lpNorm_ofReal p (f : Space → ℝ) :
    comparisonLpNorm p (fun x => (f x : ℂ)) = comparisonLpNorm p f := by
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_norm_ae (Eventually.of_forall fun x => norm_real (f x))

theorem lpNorm_fderiv_realTest p (f : Space → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    comparisonLpNorm p (fderiv ℝ (PressureRecovery.realTest f hf hc ·)) =
      comparisonLpNorm p (fderiv ℝ f) := by
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  exact Eventually.of_forall fun x =>
    (fun {f : Space → ℝ} {x : Space}
      hf ↦ show ‖fderiv ℝ (fun y => (f y : ℂ)) x‖ = ‖fderiv ℝ f x‖ by
        have hd := (ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
        simp [Function.comp_def, ofRealCLM_apply] at hd
        rw [hd]
        apply le_antisymm <;> apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) <;> intro y
        · change ‖(fderiv ℝ f x y : ℂ)‖ ≤ ‖fderiv ℝ f x‖ * ‖y‖
          simpa [norm_real] using (fderiv ℝ f x).le_opNorm y
        · have h := (ofRealCLM.comp (fderiv ℝ f x)).le_opNorm y
          change ‖(fderiv ℝ f x y : ℂ)‖ ≤ _ at h
          simpa [norm_real] using h) ((contDiff_infty.1 hf 1).differentiable (by simp) x)

theorem cutoff_lipschitz {R} (hR : 0 < R) x y :
    |ComparisonCutoffs.cutoff R x - ComparisonCutoffs.cutoff R y| ≤
      (ComparisonCutoffs.derivativeConstant 1 / R) * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ (univ : Set Space)) =>
      (contDiff_infty.1 (ComparisonCutoffs.cutoff_smooth R) 1).differentiable (by simp) z)
    (fun z (_ : z ∈ (univ : Set Space)) => ComparisonCutoffs.cutoff_fderiv_le hR z)
    (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ y) (mem_univ x)
  exact h

instance holder_six_fifths_six :
    ENNReal.HolderTriple (6 / 5) 6 1 := ⟨by
  have hz : (6 / 5 : ℝ≥0∞) ≠ 0 :=
    (ENNReal.toReal_pos_iff.1 (by norm_num : 0 < (6 / 5 : ℝ≥0∞).toReal)).1.ne'
  have hn := ENNReal.inv_ne_top.2 hz
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hn, by norm_num⟩)
    (by norm_num)).1
  rw [ENNReal.toReal_add hn (by norm_num)]
  norm_num⟩

theorem integrable_holder_pair {f : Space → ℝ} {g}
    (hf : MemLp f (6 / 5) volume) (hg : MemLp g 6 volume) :
    Integrable (fun x => (f x : ℂ) * g x) volume :=
  hf.ofReal.integrable_mul hg

/-- The scalar test in the localized pressure flux. -/
noncomputable def fluxFunction (χ : Space → ℝ) (w : Space → Space) (x : Space) : ℝ :=
  fderiv ℝ χ x (w x)

theorem fluxFunction_smooth {χ} {w}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fluxFunction χ w) :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_apply hw

theorem fluxFunction_compact {χ} (hc : HasCompactSupport χ)
    w : HasCompactSupport (fluxFunction χ w) := by
  apply (hc.fderiv ℝ).mono
  intro x hx
  change fderiv ℝ χ x ≠ 0
  intro hz
  apply hx
  simp [fluxFunction, hz]

/-- The raw complex canonical pairing, with no pressure function selected. -/
def canonicalFlux (g : Fin 3 → Fin 3 → Space → ℝ) (f : Space → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ℂ :=
  ∑ i, ∑ j, pressurePair i j (g i j) (PressureRecovery.realTest f hf hc)

theorem norm_canonicalFlux_le {g} {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {C}
    (hbound : ∀ i j,
      ‖pressurePair i j (g i j) (PressureRecovery.realTest f hf hc)‖ ≤ C) :
    ‖canonicalFlux g f hf hc‖ ≤ 9 * C := by
  calc
    _ ≤ ∑ i, ‖∑ j,
        pressurePair i j (g i j) (PressureRecovery.realTest f hf hc)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j,
        ‖pressurePair i j (g i j) (PressureRecovery.realTest f hf hc)‖ :=
      Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i, ∑ _j, C :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hbound i j))
    _ = 9 * C := by simp; ring

/-- The compact Schwartz test used on the uncommuted side of the Riesz operator. -/
def rTest (R : ℝ) (hR : 0 < R) (w : Space → Space) (hw : ContDiff ℝ ∞ w) :
    ComplexTest :=
  PressureRecovery.realTest (PressureFluxTest.cutoffTest R w)
    (PressureFluxTest.cutoffTest_smooth R hw) (PressureFluxTest.cutoffTest_hasCompactSupport hR w)

/-- The actual flux test `Dχ_R[w]`, represented in the Schwartz space. -/
def fluxTest (R : ℝ) (hR : 0 < R) (w : Space → Space) (hw : ContDiff ℝ ∞ w) :
    ComplexTest :=
  PressureRecovery.realTest (fluxFunction (ComparisonCutoffs.weight R) w)
    (fluxFunction_smooth (ComparisonCutoffs.weight_smooth R) hw)
    (fluxFunction_compact (ComparisonCutoffs.weight_hasCompactSupport hR) w)

@[simp] theorem rTest_apply R hR w
    hw x :
    rTest R hR w hw x = (PressureFluxTest.cutoffTest R w x : ℂ) := rfl

@[simp] theorem fluxTest_apply R hR w
    hw x :
    fluxTest R hR w hw x = (fderiv ℝ (ComparisonCutoffs.weight R) x (w x) : ℂ) := rfl

/-- Canonical flux for a time slice of the difference of two velocities. -/
def canonicalCutoffFlux (R : ℝ) (hR : 0 < R) (u v : VelocityField) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => u (t, x))) (hv : ContDiff ℝ ∞ (fun x => v (t, x))) : ℂ :=
  canonicalFlux (tensorDiff u v t)
    (fluxFunction (ComparisonCutoffs.weight R) (fun x => (u - v) (t, x)))
    (fluxFunction_smooth (ComparisonCutoffs.weight_smooth R) (hu.sub hv))
    (fluxFunction_compact (ComparisonCutoffs.weight_hasCompactSupport hR) _)

theorem actual_flux_eq_canonicalCutoffFlux {T t R} {u v : VelocityField}
    {p q : PressureField} (H : PressureRecovery.Hypotheses T u v p q)
    (ht : t ∈ Ioo 0 T) hR
    hu hv :
    (∫ x, (p - q) (t, x) * fderiv ℝ (ComparisonCutoffs.weight R) x ((u - v) (t, x))) =
      (canonicalCutoffFlux R hR u v t hu hv).re := by
  simpa only [canonicalCutoffFlux, canonicalFlux, fluxFunction] using!
    ActualPressureFlux.pressure_flux_eq_canonical H ht
      (ComparisonCutoffs.weight_smooth R) (ComparisonCutoffs.weight_hasCompactSupport hR)

theorem actual_flux_integrable_and_le_canonicalNorm {T t R} {u v : VelocityField}
    {p q : PressureField} (H : PressureRecovery.Hypotheses T u v p q)
    (ht : t ∈ Ioo 0 T) hR
    hu hv :
    Integrable (fun x => (p - q) (t, x) *
      fderiv ℝ (ComparisonCutoffs.weight R) x ((u - v) (t, x))) volume ∧
    |∫ x, (p - q) (t, x) * fderiv ℝ (ComparisonCutoffs.weight R) x ((u - v) (t, x))| ≤
      ‖canonicalCutoffFlux R hR u v t hu hv‖ := by
  refine ⟨ActualPressureFlux.actual_pressure_flux_integrable H ht
    (ComparisonCutoffs.weight_smooth R) (ComparisonCutoffs.weight_hasCompactSupport hR), ?_⟩
  rw [actual_flux_eq_canonicalCutoffFlux H ht hR hu hv]
  exact abs_re_le_norm _

/-- The commutator integral in the heat-kernel estimate. -/
def commutatorPair (i j : Fin 3) (h g : Space → ℝ) (ψ ψh : ComplexTest) : ℂ :=
  ∫ x, g x • (rieszTest i j ψh x - h x • rieszTest i j ψ x)

theorem pressurePair_decomposition i j {h g}
    (hg : Integrable g volume) (hhg : MemLp (fun x => h x * g x) (6 / 5) volume)
    ψ ψh :
    pressurePair i j g ψh =
      (∫ x, (h x * g x : ℝ) * rieszTest i j ψ x) + commutatorPair i j h g ψ ψh := by
  have hq := RieszTestOperators.integrable_mul_rieszTest i j ψh (by simpa [ofRealCLM_apply] using ofRealCLM.integrable_comp hg : Integrable (fun x => (g x : ℂ)) volume)
  have hl := integrable_holder_pair hhg (RieszTestOperators.memLp_rieszTest_six i j ψ)
  have he : commutatorPair i j h g ψ ψh = pressurePair i j g ψh -
      (∫ x, (h x * g x : ℝ) * rieszTest i j ψ x) := by
    rw [commutatorPair, pressurePair, ← integral_sub hq hl]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp [real_smul, ofReal_mul]
      ring
  simpa [add_comm] using (eq_sub_iff_add_eq.1 he).symm

/-- The fixed constant in the actual Riesz-test Sobolev inequality. -/
def rieszSobolevConstant : ℝ := 3 * WeightedSobolev.sobolevConstant

theorem rieszSobolevConstant_nonneg : 0 ≤ rieszSobolevConstant :=
  mul_nonneg (by norm_num) WeightedSobolev.sobolevConstant_nonneg

def localPairConstant : ℝ := rieszSobolevConstant * PressureFluxTest.cutoffDerivativeConstant

theorem localPairConstant_nonneg : 0 ≤ localPairConstant :=
  mul_nonneg rieszSobolevConstant_nonneg PressureFluxTest.cutoffDerivativeConstant_pos.le

theorem riesz_rTest_bound {R} hR {w}
    hw (hw2 : MemLp w 2 volume) i j :
    comparisonLpNorm 6 (rieszTest i j (rTest R hR w hw)) ≤ localPairConstant *
      (Real.sqrt (∫ x, ComparisonCutoffs.cutoff R x ^ 8 * gradientSq w x) / R +
        comparisonLpNorm 2 w / R ^ 2) := by
  have lpNorm_fderiv_rTest (R : ℝ) (hR : 0 < R) (w : Space → Space)
      (hw : ContDiff ℝ ∞ w) :
      comparisonLpNorm 2 (fderiv ℝ (rTest R hR w hw ·)) =
        comparisonLpNorm 2 (fderiv ℝ (PressureFluxTest.cutoffTest R w)) := lpNorm_fderiv_realTest _ _ _ _
  calc
    _ ≤ rieszSobolevConstant * comparisonLpNorm 2 (fderiv ℝ (rTest R hR w hw ·)) := by
      simpa [rieszSobolevConstant, WeightedSobolev.sobolevConstant] using
        RieszTestOperators.lpNorm_six_rieszTest_le i j (rTest R hR w hw)
    _ = rieszSobolevConstant * comparisonLpNorm 2 (fderiv ℝ (PressureFluxTest.cutoffTest R w)) := by
      rw [lpNorm_fderiv_rTest]
    _ ≤ rieszSobolevConstant * ((PressureFluxTest.cutoffDerivativeConstant / R) *
        Real.sqrt (∫ x, ComparisonCutoffs.cutoff R x ^ 8 * gradientSq w x) +
          (PressureFluxTest.cutoffDerivativeConstant / R ^ 2) * comparisonLpNorm 2 w) :=
      mul_le_mul_of_nonneg_left (PressureFluxTest.cutoffTest_derivative_bound hR hw hw2).2
        rieszSobolevConstant_nonneg
    _ = _ := by unfold localPairConstant; ring

theorem rTest_four_bound {R} hR {w}
    hw (hw2 : MemLp w 2 volume) :
    comparisonLpNorm 4 (rTest R hR w hw : Space → ℂ) ≤
      (8 * ComparisonCutoffs.derivativeConstant 1 / R) * comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
        comparisonLpNorm 6 (fun x => ComparisonCutoffs.cutoff R x ^ 4 • w x) ^ (3 / 4 : ℝ) := by
  have lpNorm_rTest (R : ℝ) (hR : 0 < R) (w : Space → Space)
      (hw : ContDiff ℝ ∞ w) (p : ℝ≥0∞) :
      comparisonLpNorm p (rTest R hR w hw : Space → ℂ) = comparisonLpNorm p (PressureFluxTest.cutoffTest R w) := lpNorm_ofReal _ _
  rw [lpNorm_rTest]
  exact (PressureFluxTest.cutoffTest_four_bound hR hw hw2).2

/-- The local part of one canonical pressure component is an actual integrable pairing. -/
theorem localized_pair_bound {R} hR {u v} {t}
    (hu : ContDiff ℝ ∞ (fun x => u (t, x))) (hv : ContDiff ℝ ∞ (fun x => v (t, x)))
    (hw2 : MemLp (fun x => (u - v) (t, x)) 2 volume)
    (hu3 : MemLp (fun x => u (t, x)) 3 volume) i j :
    Integrable (fun x => (ComparisonCutoffs.multiplier R x * tensorDiff u v t i j x : ℝ) *
      rieszTest i j (rTest R hR (fun x => (u - v) (t, x)) (hu.sub hv)) x) volume ∧
    ‖∫ x, (ComparisonCutoffs.multiplier R x * tensorDiff u v t i j x : ℝ) *
      rieszTest i j (rTest R hR (fun x => (u - v) (t, x)) (hu.sub hv)) x‖ ≤
      localPairConstant *
        (comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (3 / 2 : ℝ) *
            cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) +
          2 * comparisonLpNorm 2 (fun x => (u - v) (t, x)) * comparisonLpNorm 3 (fun x => u (t, x))) *
        (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R +
          comparisonLpNorm 2 (fun x => (u - v) (t, x)) / R ^ 2) := by
  have ht := LocalizedTensorBounds.weighted_tensorDiff_bound
    (ComparisonCutoffs.cutoff_smooth R).continuous
    (ComparisonCutoffs.cutoff_hasCompactSupport hR) hu.continuous hv.continuous hw2 hu3
    (ComparisonCutoffs.cutoff_nonneg R) (ComparisonCutoffs.cutoff_le_one R) i j
  have hr := RieszTestOperators.memLp_rieszTest_six i j
    (rTest R hR (fun x => (u - v) (t, x)) (hu.sub hv))
  refine ⟨integrable_holder_pair ht.1 hr, ?_⟩
  have hM := LpNormTools.lpNorm_nonneg 2 (fun x => (u - v) (t, x))
  have hU := LpNormTools.lpNorm_nonneg 3 (fun x => u (t, x))
  have hB := LpNormTools.lpNorm_nonneg 6 (fun x => ComparisonCutoffs.cutoff R x ^ 4 • (u - v) (t, x))
  calc
    _ ≤ comparisonLpNorm (6 / 5) (fun x => ComparisonCutoffs.cutoff R x ^ 2 * tensorDiff u v t i j x) *
        comparisonLpNorm 6 (rieszTest i j (rTest R hR (fun x => (u - v) (t, x)) (hu.sub hv))) :=
      (fun {f : Space → ℝ} {g : Space → ℂ}
      (hf : MemLp f (6 / 5) volume) (hg : MemLp g 6 volume) ↦ show ‖∫ x, (f x : ℂ) * g x‖ ≤ comparisonLpNorm (6 / 5) f * comparisonLpNorm 6 g by
          have hfc : MemLp (fun x => (f x : ℂ)) (6 / 5) volume := hf.ofReal
          have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hfc.eLpNorm_ne_top hg.eLpNorm_ne_top) (show eLpNorm (fun x => (f x : ℂ) * g x) 1 volume ≤
              eLpNorm (fun x => (f x : ℂ)) (6 / 5) volume * eLpNorm g 6 volume by
              simpa [ENNReal.coe_one, one_mul] using
                eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm hfc.1 hg.1
                  (fun a b => a * b) 1
                  (Eventually.of_forall fun x => by simp [nnnorm_mul]))
          change comparisonLpNorm 1 (fun x => (f x : ℂ) * g x) ≤
            (eLpNorm (fun x => (f x : ℂ)) (6 / 5) volume * eLpNorm g 6 volume).toReal at ht
          rw [ENNReal.toReal_mul] at ht
          change comparisonLpNorm 1 (fun x => (f x : ℂ) * g x) ≤
            comparisonLpNorm (6 / 5) (fun x => (f x : ℂ)) * comparisonLpNorm 6 g at ht
          rw [lpNorm_ofReal] at ht
          calc
            ‖∫ x, (f x : ℂ) * g x‖ ≤ ∫ x, ‖(f x : ℂ) * g x‖ := norm_integral_le_integral_norm _
            _ = comparisonLpNorm 1 (fun x => (f x : ℂ) * g x) :=
              (LpNormTools.lpNorm_one_eq_integral_norm (integrable_holder_pair hf hg)).symm
            _ ≤ _ := ht) ht.1 hr
    _ ≤ (comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (3 / 2 : ℝ) *
            cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) +
          2 * comparisonLpNorm 2 (fun x => (u - v) (t, x)) * comparisonLpNorm 3 (fun x => u (t, x))) *
        (localPairConstant * (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R +
          comparisonLpNorm 2 (fun x => (u - v) (t, x)) / R ^ 2)) := by
      apply mul_le_mul ht.2 (riesz_rTest_bound hR (hu.sub hv) hw2 i j)
        (LpNormTools.lpNorm_nonneg _ _)
      unfold cutoffL6
      positivity
    _ = _ := by ring

theorem norm_cutoff_pressurePair_le_local_commutator {R} hR
    {u v : VelocityField} {t}
    (hu : ContDiff ℝ ∞ (fun x => u (t, x))) (hv : ContDiff ℝ ∞ (fun x => v (t, x)))
    (hw2 : MemLp (fun x => (u - v) (t, x)) 2 volume)
    (hu3 : MemLp (fun x => u (t, x)) 3 volume) i j
    (hg : Integrable (tensorDiff u v t i j) volume) :
    ‖pressurePair i j (tensorDiff u v t i j)
      (fluxTest R hR (fun x => (u - v) (t, x)) (hu.sub hv))‖ ≤
      localPairConstant *
        (comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (3 / 2 : ℝ) *
            cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) +
          2 * comparisonLpNorm 2 (fun x => (u - v) (t, x)) * comparisonLpNorm 3 (fun x => u (t, x))) *
        (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R +
          comparisonLpNorm 2 (fun x => (u - v) (t, x)) / R ^ 2) +
      ‖commutatorPair i j (ComparisonCutoffs.multiplier R) (tensorDiff u v t i j)
        (rTest R hR (fun x => (u - v) (t, x)) (hu.sub hv))
        (fluxTest R hR (fun x => (u - v) (t, x)) (hu.sub hv))‖ := by
  have ht := LocalizedTensorBounds.weighted_tensorDiff_bound
    (ComparisonCutoffs.cutoff_smooth R).continuous
    (ComparisonCutoffs.cutoff_hasCompactSupport hR) hu.continuous hv.continuous hw2 hu3
    (ComparisonCutoffs.cutoff_nonneg R) (ComparisonCutoffs.cutoff_le_one R) i j
  rw [pressurePair_decomposition i j hg ht.1]
  exact (norm_add_le _ _).trans (add_le_add_left (localized_pair_bound hR hu hv hw2 hu3 i j).2 _)

/-- The coefficient after fixing uniform bounds for the three data norms. -/
def uniformCoefficient (C₁ C₂ M₀ U₀ G₀ : ℝ) : ℝ :=
  C₁ * (M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (M₀ + 1) +
    C₂ * G₀ * M₀ ^ (1 / 4 : ℝ)

theorem uniformCoefficient_nonneg {C₁ C₂ M₀ U₀ G₀}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM₀ : 0 ≤ M₀) (hU₀ : 0 ≤ U₀) (hG₀ : 0 ≤ G₀) :
    0 ≤ uniformCoefficient C₁ C₂ M₀ U₀ G₀ := by
  unfold uniformCoefficient
  positivity

theorem rpow_three_fourths_div {R : ℝ} (hR : 0 < R) :
    R ^ (-(3 / 4 : ℝ)) / R = R ^ (-(7 / 4 : ℝ)) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one R, ← Real.rpow_add hR]
  norm_num

/-- The fixed coefficient after combining the commutator and test-function bounds. -/
def commutatorConstant : ℝ :=
  (rieszCommutatorConstant * max (2 * ComparisonCutoffs.derivativeConstant 1) 1) *
    (8 * ComparisonCutoffs.derivativeConstant 1)

theorem commutatorConstant_nonneg : 0 ≤ commutatorConstant := by
  have hH := rieszCommutatorConstant_pos.le
  have hD := (ComparisonCutoffs.derivativeConstant_pos 1).le
  have hm : 0 ≤ max (2 * ComparisonCutoffs.derivativeConstant 1) 1 :=
    zero_le_one.trans (le_max_right _ _)
  unfold commutatorConstant
  positivity

theorem cutoff_commutator_bound {R} hR {w}
    hw (hw2 : MemLp w 2 volume) {g}
    (hg : Integrable g volume) i j :
    ‖commutatorPair i j (ComparisonCutoffs.multiplier R) g
      (rTest R hR w hw) (fluxTest R hR w hw)‖ ≤
      commutatorConstant * comparisonLpNorm 1 g * comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
        R ^ (-(7 / 4 : ℝ)) *
          comparisonLpNorm 6 (fun x => ComparisonCutoffs.cutoff R x ^ 4 • w x) ^ (3 / 4 : ℝ) := by
  have hH := rieszCommutatorConstant_pos.le
  have hD := (ComparisonCutoffs.derivativeConstant_pos 1).le
  have hm : 0 ≤ max (2 * ComparisonCutoffs.derivativeConstant 1) 1 :=
    zero_le_one.trans (le_max_right _ _)
  have hG := LpNormTools.lpNorm_nonneg 1 g
  have hRp := Real.rpow_nonneg hR.le (-(3 / 4 : ℝ))
  calc
    _ ≤ (rieszCommutatorConstant * max (2 * ComparisonCutoffs.derivativeConstant 1) 1) *
        R ^ (-(3 / 4 : ℝ)) * comparisonLpNorm 1 g * comparisonLpNorm 4 (rTest R hR w hw : Space → ℂ) := (riesz_commutator_pair_bound i j hR
            (ComparisonCutoffs.cutoff_smooth R).continuous.measurable
            (ComparisonCutoffs.cutoff_mem_Icc R) (cutoff_lipschitz hR) hg
            (rTest R hR w hw) (fluxTest R hR w hw)
            ((fun R hR w
              hw x ↦ show fluxTest R hR w hw x = ComparisonCutoffs.cutoff R x ^ 2 • rTest R hR w hw x by
                rw [fluxTest_apply, rTest_apply, ← PressureFluxTest.cutoffTest_flux_identity]
                simp [ComparisonCutoffs.multiplier, real_smul]) R hR w hw) ((rTest R hR w hw).memLp 4))
    _ ≤ (rieszCommutatorConstant * max (2 * ComparisonCutoffs.derivativeConstant 1) 1) *
        R ^ (-(3 / 4 : ℝ)) * comparisonLpNorm 1 g *
          ((8 * ComparisonCutoffs.derivativeConstant 1 / R) * comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
            comparisonLpNorm 6 (fun x => ComparisonCutoffs.cutoff R x ^ 4 • w x) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (rTest_four_bound hR hw hw2) (by positivity)
    _ = _ := by
      rw [← rpow_three_fourths_div hR]
      unfold commutatorConstant
      ring

/-- One constant works for all radii and all smooth slices satisfying the fixed norm bounds. -/
theorem exists_uniform_canonicalCutoffFlux_bound M₀ U₀ G₀
    (hM₀ : 0 ≤ M₀) (hU₀ : 0 ≤ U₀) (hG₀ : 0 ≤ G₀) :
    ∃ CP, 0 ≤ CP ∧ ∀ (R : ℝ) (hR : 1 ≤ R) (u v : VelocityField) (t : ℝ)
      (hu : ContDiff ℝ ∞ (fun x => u (t, x))) (hv : ContDiff ℝ ∞ (fun x => v (t, x))),
      MemLp (fun x => (u - v) (t, x)) 2 volume →
      MemLp (fun x => u (t, x)) 3 volume →
      (∀ i j, Integrable (tensorDiff u v t i j) volume) →
      comparisonLpNorm 2 (fun x => (u - v) (t, x)) ≤ M₀ →
      comparisonLpNorm 3 (fun x => u (t, x)) ≤ U₀ →
      (∀ i j, comparisonLpNorm 1 (tensorDiff u v t i j) ≤ G₀) →
      ‖canonicalCutoffFlux R (zero_lt_one.trans_le hR) u v t hu hv‖ ≤ CP *
        ((cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) + 1) *
          (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R + 1 / R ^ 2) +
          R ^ (-(7 / 4 : ℝ)) * cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ)) := by
  refine ⟨9 * uniformCoefficient localPairConstant commutatorConstant M₀ U₀ G₀,
    mul_nonneg (by norm_num)
      (uniformCoefficient_nonneg localPairConstant_nonneg commutatorConstant_nonneg hM₀ hU₀ hG₀), ?_⟩
  intro R hR u v t hu hv hw2 hu3 hg hM hU hG
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hA : 0 ≤ dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t := Real.sqrt_nonneg _
  have hB : 0 ≤ cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t :=
    LpNormTools.lpNorm_nonneg _ _
  simpa only [mul_assoc] using ((fun {R : ℝ} hR {u v : VelocityField} {t : ℝ}
      hu hv
      (hw2 : MemLp (fun x => (u - v) (t, x)) 2 volume)
      (hu3 : MemLp (fun x => u (t, x)) 3 volume)
      (hg : ∀ i j : Fin 3, Integrable (tensorDiff u v t i j) volume)
      {G : ℝ} (hG : ∀ i j : Fin 3, comparisonLpNorm 1 (tensorDiff u v t i j) ≤ G) ↦ show ‖canonicalCutoffFlux R hR u v t hu hv‖ ≤ 9 *
        (localPairConstant *
          (comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (3 / 2 : ℝ) *
              cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) +
            2 * comparisonLpNorm 2 (fun x => (u - v) (t, x)) * comparisonLpNorm 3 (fun x => u (t, x))) *
          (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R +
            comparisonLpNorm 2 (fun x => (u - v) (t, x)) / R ^ 2) +
        commutatorConstant * G * comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (1 / 4 : ℝ) *
          R ^ (-(7 / 4 : ℝ)) * cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ)) by
      have norm_canonicalCutoffFlux_le (R : ℝ) (hR : 0 < R) (u v : VelocityField) (t : ℝ)
          (hu : ContDiff ℝ ∞ (fun x => u (t, x))) (hv : ContDiff ℝ ∞ (fun x => v (t, x)))
          {C : ℝ} (hC : ∀ i j, ‖pressurePair i j (tensorDiff u v t i j)
            (fluxTest R hR (fun x => (u - v) (t, x)) (hu.sub hv))‖ ≤ C) :
          ‖canonicalCutoffFlux R hR u v t hu hv‖ ≤ 9 * C := norm_canonicalFlux_le _ _ hC
      apply norm_canonicalCutoffFlux_le
      intro i j
      refine ((fun {R : ℝ} hR {u v : VelocityField} {t : ℝ}
          hu hv
          hw2
          hu3 (i j : Fin 3)
          hg ↦ ((norm_cutoff_pressurePair_le_local_commutator hR hu hv hw2 hu3 i j hg).trans
          (add_le_add_right (cutoff_commutator_bound hR (hu.sub hv) hw2 hg i j) _) : ‖pressurePair i j (tensorDiff u v t i j)
            (fluxTest R hR (fun x => (u - v) (t, x)) (hu.sub hv))‖ ≤
            localPairConstant *
              (comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (3 / 2 : ℝ) *
                  cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) +
                2 * comparisonLpNorm 2 (fun x => (u - v) (t, x)) * comparisonLpNorm 3 (fun x => u (t, x))) *
              (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R +
                comparisonLpNorm 2 (fun x => (u - v) (t, x)) / R ^ 2) +
            commutatorConstant * comparisonLpNorm 1 (tensorDiff u v t i j) *
              comparisonLpNorm 2 (fun x => (u - v) (t, x)) ^ (1 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) *
                cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ))) hR hu hv hw2 hu3 i j (hg i j)).trans (add_le_add_right ?_ _)
      have hM := Real.rpow_nonneg
        (LpNormTools.lpNorm_nonneg 2 (fun x => (u - v) (t, x))) (1 / 4 : ℝ)
      have hB := Real.rpow_nonneg
        (LpNormTools.lpNorm_nonneg 6 (fun x => ComparisonCutoffs.cutoff R x ^ 4 • (u - v) (t, x)))
        (3 / 4 : ℝ)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hG i j) commutatorConstant_nonneg) hM)
          (Real.rpow_nonneg hR.le _)) hB) hR0 hu hv hw2 hu3 hg hG).trans (mul_le_mul_of_nonneg_left ((fun {C₁ C₂ M₀ U₀ G₀ M U G A B R : ℝ}
        (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM₀ : 0 ≤ M₀) (hU₀ : 0 ≤ U₀) (hG₀ : 0 ≤ G₀)
        (hM : 0 ≤ M) (hU : 0 ≤ U) _hG (hA : 0 ≤ A) (hB : 0 ≤ B)
        (hMM : M ≤ M₀) (hUU : U ≤ U₀) (hGG : G ≤ G₀) (hR : 0 < R) ↦ show C₁ * (M ^ (3 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + 2 * M * U) *
            (A / R + M / R ^ 2) +
          C₂ * G * M ^ (1 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) ≤
        uniformCoefficient C₁ C₂ M₀ U₀ G₀ *
          ((B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
            R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ)) by
        have hMp := Real.rpow_le_rpow hM hMM (by norm_num : 0 ≤ (3 / 2 : ℝ))
        have hJ := Real.rpow_le_rpow hM hMM (by norm_num : 0 ≤ (1 / 4 : ℝ))
        have hB₁ := Real.rpow_nonneg hB (1 / 2 : ℝ)
        have hB₃ := Real.rpow_nonneg hB (3 / 4 : ℝ)
        have hK := Real.rpow_nonneg hM₀ (3 / 2 : ℝ)
        have hN := Real.rpow_nonneg hM₀ (1 / 4 : ℝ)
        have hRp := Real.rpow_nonneg hR.le (-(7 / 4 : ℝ))
        have hMU : 2 * M * U ≤ 2 * M₀ * U₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMM (by norm_num)) hUU hU (by positivity)
        have hAR : 0 ≤ A / R := div_nonneg hA hR.le
        have hI : 0 ≤ 1 / R ^ 2 := by positivity
        have hD : A / R + M / R ^ 2 ≤ (M₀ + 1) * (A / R + 1 / R ^ 2) := by
          have hL := (div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).2 hMM
          have hF : M / R ^ 2 ≤ M₀ * (1 / R ^ 2) := by simpa only [mul_one_div] using hL
          linarith only [hF, mul_nonneg hM₀ hAR, hI]
        have hE : C₂ * G * M ^ (1 / 4 : ℝ) ≤ C₂ * G₀ * M₀ ^ (1 / 4 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGG hC₂) hJ
            (Real.rpow_nonneg hM _) (mul_nonneg hC₂ hG₀)
        have hK₁ : 0 ≤ C₁ * (M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (M₀ + 1) := by positivity
        have hK₂ : 0 ≤ C₂ * G₀ * M₀ ^ (1 / 4 : ℝ) := by positivity
        have hE₁ : 0 ≤ (B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) := by positivity
        have hE₂ : 0 ≤ R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) := mul_nonneg hRp hB₃
        unfold uniformCoefficient
        linarith only [add_le_add (show C₁ * (M ^ (3 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + 2 * M * U) * (A / R + M / R ^ 2) ≤
            (C₁ * (M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (M₀ + 1)) *
              ((B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2)) by
            calc
              _ ≤ (C₁ * ((M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (B ^ (1 / 2 : ℝ) + 1))) *
                  ((M₀ + 1) * (A / R + 1 / R ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (show M ^ (3 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + 2 * M * U ≤
            (M₀ ^ (3 / 2 : ℝ) + 2 * M₀ * U₀) * (B ^ (1 / 2 : ℝ) + 1) by
                    have h := add_le_add (mul_le_mul_of_nonneg_right hMp hB₁) hMU
                    have hH : 0 ≤ 2 * M₀ * U₀ := by positivity
                    exact h.trans (by linarith only [hK, mul_nonneg hH hB₁])) hC₁) hD (by positivity) (by positivity)
              _ = _ := by ring) (show C₂ * G * M ^ (1 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ) ≤
            (C₂ * G₀ * M₀ ^ (1 / 4 : ℝ)) * (R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ)) by
                  calc
                    _ = (C₂ * G * M ^ (1 / 4 : ℝ)) * (R ^ (-(7 / 4 : ℝ)) * B ^ (3 / 4 : ℝ)) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_right hE (mul_nonneg hRp hB₃)), mul_nonneg hK₁ hE₂, mul_nonneg hK₂ hE₁]) localPairConstant_nonneg commutatorConstant_nonneg
      hM₀ hU₀ hG₀ (LpNormTools.lpNorm_nonneg 2 (fun x => (u - v) (t, x)))
      (LpNormTools.lpNorm_nonneg 3 (fun x => u (t, x))) hG₀ hA hB hM hU (le_refl G₀) hR0) (by norm_num : (0 : ℝ) ≤ 9))

/-- The physical pressure flux has a single bound uniform in time and cutoff radius.
All hypotheses on the pressure are exactly those already present in pressure recovery. -/
theorem exists_uniform_actual_pressure_flux_bound {T} {u v : VelocityField}
    {p q : PressureField} (H : PressureRecovery.Hypotheses T u v p q)
    M₀ U₀ G₀ (hM₀ : 0 ≤ M₀) (hU₀ : 0 ≤ U₀) (hG₀ : 0 ≤ G₀)
    (hM : ∀ t ∈ Icc 0 T, MemLp (fun x => (u - v) (t, x)) 2 volume ∧
      comparisonLpNorm 2 (fun x => (u - v) (t, x)) ≤ M₀)
    (hU : ∀ t ∈ Icc 0 T, MemLp (fun x => u (t, x)) 3 volume ∧
      comparisonLpNorm 3 (fun x => u (t, x)) ≤ U₀)
    (hG : ∀ t ∈ Icc 0 T, ∀ i j,
      Integrable (tensorDiff u v t i j) volume ∧ comparisonLpNorm 1 (tensorDiff u v t i j) ≤ G₀) :
    ∃ CP, 0 ≤ CP ∧ ∀ R, 1 ≤ R → ∀ t ∈ Ioo 0 T,
      |∫ x, (p - q) (t, x) * fderiv ℝ (ComparisonCutoffs.weight R) x ((u - v) (t, x))| ≤ CP *
        ((cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (1 / 2 : ℝ) + 1) *
          (dissipationRoot (ComparisonCutoffs.cutoff R) (u - v) t / R + 1 / R ^ 2) +
          R ^ (-(7 / 4 : ℝ)) * cutoffL6 (ComparisonCutoffs.cutoff R) (u - v) t ^ (3 / 4 : ℝ)) := by
  obtain ⟨CP, hCP, hA⟩ := exists_uniform_canonicalCutoffFlux_bound M₀ U₀ G₀ hM₀ hU₀ hG₀
  refine ⟨CP, hCP, ?_⟩
  intro R hR t ht
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hu := NavierStokes.PeriodicUniqueness.spatial_smooth H.smooth_u ht'
  have hv := NavierStokes.PeriodicUniqueness.spatial_smooth H.smooth_v ht'
  exact (actual_flux_integrable_and_le_canonicalNorm H ht (zero_lt_one.trans_le hR) hu hv).2.trans
    (hA R hR u v t hu hv (hM t ht').1 (hU t ht').1 (fun i j => (hG t ht' i j).1)
      (hM t ht').2 (hU t ht').2 (fun i j => (hG t ht' i j).2))

end NavierStokesR3.PressureFlux
