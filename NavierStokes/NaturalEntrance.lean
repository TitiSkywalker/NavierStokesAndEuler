module

public import NavierStokes.ProfileHistories
public import NavierStokes.NaturalProfile
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
public import Std.Data.DTreeMap.Internal.Balancing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Order.Compact
open intervalIntegral

@[expose] public section

/-!
# Entrance estimates for the actual natural profiles

The source and cone coordinates below are expressions in the actual smooth
profiles. Uniform estimates and the regular radial integral are used to check
the entrance test before any outgoing controlled continuation.
-/

noncomputable section

namespace NavierStokes.NaturalEntrance

open Set Filter NaturalProfile NaturalAxisBridge NaturalAxisCoefficients
open scoped Topology ContDiff

local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedAddCommGroup (AxisCoefficientSpace.AxisSpace I ε) := inferInstance
local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedSpace ℝ (AxisCoefficientSpace.AxisSpace I ε) := inferInstance

def Sq (h : ℝ) (f U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -transportW h V p * (1 + p.1 * partialY f p / f p) -
    h * (1 - 2 * p.2 * U p) - transportH h U p * (partialEta f p / f p)

def p1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * p.1 * partialY f p / f p

def ns (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -2 * partialY U p

def angularVelocity (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (2 * p.1) * f p

def p2 (f U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * ns U p / angularVelocity f p

def coneSize (f U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p1 f p + (p2 f U p) ^ 2 / p1 f p

theorem Sq_eq_radial {h j Λ} {P0 a₀} {f U V Pr}
    (hs : IsNaturalSolution h j Λ P0 a₀ f U V Pr)
    {p} (hp : p ∈ domain Λ) (hf : f p ≠ 0) :
    Sq h f U V p = -2 * NaturalAxisData.L h p.2 * radialDifferential 2 f p / f p := by
  have he := hs.angular_equation p hp
  unfold Sq
  apply (eq_div_iff hf).2
  field_simp
  linear_combination he

/-- The strictly positive axis contribution is quantitative on the entire
original parameter interval. -/
theorem base_source_lower {h j} (hsmall : NaturalAxisRange.Parameters h j)
    {η} (hη : η ∈ Icc (-1 : ℝ) 1) :
    (29 / 10 : ℝ) < -NaturalAxisData.W h j η -
      h * (1 - 2 * η * NaturalAxisData.U j η) := NaturalAxisRange.base_source_lower hsmall hη

theorem chi_zero_imp_H_zero h j {σ η} (hσ : 0 < σ)
    (hchi : NaturalAxisData.chi h j σ η = 0) : NaturalAxisData.H h j η = 0 := (pow_eq_zero_iff (by norm_num)).1 ((div_eq_zero_iff.1 hchi).resolve_right (by positivity : NaturalAxisData.H h j η ^ 2 + σ ^ 2 ≠ 0) : NaturalAxisData.H h j η ^ 2 = 0)

theorem gradient_zero_of_chi_zero h j {σ η} (hσ : 0 < σ)
    (hchi : NaturalAxisData.chi h j σ η = 0) : realGradient h j σ η = 0 := by
  simp [realGradient, chi_zero_imp_H_zero h j hσ hchi]

/-- Compactness supplies one absorption scale when the limiting remainder
is already positive on the zero set of the nonnegative growing coefficient. -/
theorem compact_absorption {K} [TopologicalSpace K] [CompactSpace K]
    (χ R : K → ℝ) (hχ : Continuous χ) (hR : Continuous R)
    (hnonneg : ∀ p, 0 ≤ χ p) b (hzero : ∀ p, χ p = 0 → b < R p) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ p, b < Λ * χ p + R p := by
  let U : ℝ → Set K := fun a => {p | b < a * χ p + R p}
  have hU : ∀ a, IsOpen (U a) := fun a =>
    isOpen_lt continuous_const ((continuous_const.mul hχ).add hR)
  have hA : (univ : Set K) ⊆ ⋃ a, U a := by
    intro p _
    by_cases hp : χ p = 0
    · apply mem_iUnion.2 ⟨0, ?_⟩
      simpa [U] using hzero p hp
    · have hp' : 0 < χ p := lt_of_le_of_ne (hnonneg p) (Ne.symm hp)
      apply mem_iUnion.2 ⟨(b - R p + 1) / χ p, ?_⟩
      change b < (b - R p + 1) / χ p * χ p + R p
      rw [div_mul_cancel₀ _ hp]
      linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hA
  let M : ℝ := 1 + ∑ a ∈ s, |a|
  have hB : 0 ≤ ∑ a ∈ s, |a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨M, by dsimp [M]; linarith, ?_⟩
  intro Λ hΛ p
  have hc : ∃ a ∈ s, b < a * χ p + R p := by
    simpa [U, mem_iUnion, mem_ofPred_eq, exists_prop] using hs (mem_univ p)
  obtain ⟨a, ha, hpa⟩ := hc
  have ham : a ≤ M := by grind [Finset.single_le_sum, abs_nonneg, le_abs_self]
  exact hpa.trans_le (add_le_add_left
    (mul_le_mul_of_nonneg_right (ham.trans hΛ) (hnonneg p)) _)

/-- A continuous expression satisfies a uniform small-perturbation estimate
around its zero-perturbation graph over a compact parameter set. -/
theorem compact_small_perturbation {K E} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [ProperSpace E] (F : K × E → ℝ) (hF : Continuous F)
    {ε} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ p e, ‖e‖ < δ → |F (p, e) - F (p, 0)| < ε := by
  have hA : IsCompact ((univ : Set K) ×ˢ Metric.closedBall (0 : E) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  have hu := hA.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro p e he
  have he1 : ‖e‖ < 1 := he.trans_le (min_le_left _ _)
  have heδ : ‖e‖ < δ := he.trans_le (min_le_right _ _)
  have hp : (p, e) ∈ (univ : Set K) ×ˢ Metric.closedBall (0 : E) 1 :=
    ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using he1.le⟩
  have hp0 : (p, (0 : E)) ∈ (univ : Set K) ×ˢ Metric.closedBall (0 : E) 1 :=
    ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩
  have hd : dist (p, e) (p, (0 : E)) < δ := by aesop
  simpa [Real.dist_eq] using hδF (p, e) hp (p, 0) hp0 hd

theorem radial_flux_hasDerivAt {f} {X : ℝ} (hf : ContDiffAt ℝ 2 f X) :
    HasDerivAt (fun x => x ^ 2 * deriv f x)
      (X * (X * deriv (deriv f) X + 2 * deriv f X)) X := by
  have hf' : ContDiffAt ℝ 1 (deriv f) X := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  convert! ((hasDerivAt_id X).fun_pow 2).fun_mul
    (hf'.differentiableAt (by norm_num)).hasDerivAt using 1
  simp [Nat.cast_ofNat, pow_one, Nat.reduceSub, mul_one, id_eq]
  ring

def entranceSet : Set (ℝ × ℝ) := Icc (0 : ℝ) (41 / 10) ×ˢ Icc (-1 : ℝ) 1

instance : CompactSpace entranceSet :=
  isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)

theorem entrance_mem_strip {p} (hp : p ∈ entranceSet) :
    p ∈ AxisEvaluation.strip window 20 := by
  refine ⟨?_, original_interval_interior hp.2⟩
  constructor <;> linarith [hp.1.1, hp.1.2]

theorem entrance_abs_le_five {p} (hp : p ∈ entranceSet) : |p.1| ≤ 5 := by
  rw [abs_of_nonneg hp.1.1]
  linarith [hp.1.2]

abbrev CoefficientPair (ε : ℝ) :=
  AxisCoefficientSpace.AxisSpace window ε × AxisCoefficientSpace.AxisSpace window ε

/-- The finite jets needed by the angular source, including the genuine
bounded average operator. -/
def sourceJets {ε : ℝ} (hε : 0 < ε) (x : CoefficientPair ε) (p : ℝ × ℝ) : Fin 6 → ℝ :=
  ![AxisEvaluation.mixedSeries window ε x.1 0 0 p,
    AxisEvaluation.mixedSeries window ε x.1 1 0 p,
    AxisEvaluation.mixedSeries window ε x.1 0 1 p,
    AxisEvaluation.mixedSeries window ε x.2 0 0 p,
    AxisEvaluation.mixedSeries window ε (AxisOperators.average window hε x.2) 0 0 p,
    AxisEvaluation.mixedSeries window ε (AxisOperators.average window hε x.2) 0 1 p]

def sourceJetConstant (ε : ℝ) : ℝ := 1 + AxisEvaluation.jetBound ε 5 0 0 +
  AxisEvaluation.jetBound ε 5 1 0 + AxisEvaluation.jetBound ε 5 0 1

theorem sourceJetConstant_pos {ε} (hε : 0 < ε) : 0 < sourceJetConstant ε := by
  have h0 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 0 0
  have h1 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 1 0
  have h2 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 0 1
  unfold sourceJetConstant
  linarith

attribute [local simp] sourceJets

theorem sourceJets_sub_bound {ε} hε (x y : CoefficientPair ε)
    {p} (hp : p ∈ entranceSet) :
    ‖sourceJets hε x p - sourceJets hε y p‖ ≤ sourceJetConstant ε * ‖x - y‖ := by
  let N := ‖x - y‖
  have hN : 0 ≤ N := norm_nonneg (x - y)
  have hj0 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 0 0
  have hj1 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 1 0
  have hj2 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 0 1
  have hc0 : AxisEvaluation.jetBound ε 5 0 0 ≤ sourceJetConstant ε := by
    unfold sourceJetConstant
    linarith
  have hc1 : AxisEvaluation.jetBound ε 5 1 0 ≤ sourceJetConstant ε := by
    unfold sourceJetConstant
    linarith
  have hc2 : AxisEvaluation.jetBound ε 5 0 1 ≤ sourceJetConstant ε := by
    unfold sourceJetConstant
    linarith
  have hA : ‖x.1 - y.1‖ ≤ N := norm_fst_le (x - y)
  have hC : ‖x.2 - y.2‖ ≤ N := norm_snd_le (x - y)
  have hB : ‖AxisOperators.average window hε x.2 - AxisOperators.average window hε y.2‖ ≤ N := by
    simp only [← map_sub]
    exact ((AxisOperators.average window hε).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (AxisOperators.norm_average_le window hε) (norm_nonneg _)).trans
        (by simpa using hC))
  have hb (A B : AxisCoefficientSpace.AxisSpace window ε) (k m : ℕ)
      (hAB : ‖A - B‖ ≤ N) (hc : AxisEvaluation.jetBound ε 5 k m ≤ sourceJetConstant ε) :
      ‖AxisEvaluation.mixedSeries window ε A k m p -
        AxisEvaluation.mixedSeries window ε B k m p‖ ≤ sourceJetConstant ε * N := (AxisEvaluation.mixedSeries_sub_bound window hε (by norm_num) (by norm_num)
      A B k m (entrance_abs_le_five hp)).trans
      ((mul_le_mul_of_nonneg_left hAB
        (AxisEvaluation.jetBound_nonneg hε (by norm_num) k m)).trans
          (mul_le_mul_of_nonneg_right hc hN))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sourceJetConstant_pos hε).le hN)).2
  intro i
  fin_cases i
  · simpa using hb x.1 y.1 0 0 hA hc0
  · simpa using hb x.1 y.1 1 0 hA hc1
  · simpa using hb x.1 y.1 0 1 hA hc2
  · simpa using hb x.2 y.2 0 0 hC hc0
  · simpa using hb _ _ 0 0 hB hc0
  · simpa using hb _ _ 0 1 hB hc2

theorem sourceJets_continuous {ε} hε (x : CoefficientPair ε) :
    Continuous (fun p : entranceSet => sourceJets hε x p) := by
  have hm (A : AxisCoefficientSpace.AxisSpace window ε) (k m : ℕ) :
      Continuous (fun p : entranceSet => AxisEvaluation.mixedSeries window ε A k m p) := by
    apply continuous_iff_continuousAt.2
    intro p
    exact (AxisEvaluation.mixedSeries_smooth window hε A k m
      (entrance_mem_strip p.property)).continuousAt.comp continuous_subtype_val.continuousAt
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using hm x.1 0 0
  · simpa using hm x.1 1 0
  · simpa using hm x.1 0 1
  · simpa using hm x.2 0 0
  · aesop
  · aesop

/-- Subtracting the growing term `L Λ χ` leaves this continuous expression.
The clipped denominator agrees with every profile used below and makes the
finite-dimensional uniform-continuity argument global. -/
def sourceRemainder (h j σ : ℝ) (p : ℝ × ℝ) (t : ℝ) (v : Fin 6 → ℝ) : ℝ :=
  let phi := max (1 / 8 : ℝ) (v 0)
  let W := NaturalAxisData.W h j p.2 -
    t * (2 * NaturalAxisData.D h * p.2 * v 4 + NaturalAxisData.d p.2 * v 5)
  let U := NaturalAxisData.U j p.2 + t * v 3
  let H := NaturalAxisData.H h j p.2 + t * NaturalAxisData.d p.2 * v 3
  show ℝ from -W * (1 + p.1 * v 1 / phi) - h * (1 - 2 * p.2 * U) - H * (v 2 / phi) -
      NaturalAxisData.d p.2 * v 3 * realGradient h j σ p.2

theorem realGradient_continuous h j {σ} (hσ : 0 < σ) :
    Continuous (realGradient h j σ) := by
  have hA : ∀ η, NaturalAxisData.H h j η ^ 2 + σ ^ 2 ≠ 0 := by
    intro η
    positivity
  have hL : Continuous (NaturalAxisData.L h) := by unfold NaturalAxisData.L; fun_prop
  have hH := (NaturalAxisData.H_contDiff h j).continuous
  exact (hL.neg.mul hH).div ((hH.pow 2).add continuous_const) hA

theorem sourceRemainder_continuous h j {σ} (hσ : 0 < σ) :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × (Fin 6 → ℝ)) =>
      sourceRemainder h j σ z.1 z.2.1 z.2.2) := by
  have hc := realGradient_continuous h j hσ
  have hn : ∀ v : Fin 6 → ℝ, max (1 / 8 : ℝ) (v 0) ≠ 0 := by grind [le_max_left]
  dsimp [sourceRemainder, NaturalAxisData.W, NaturalAxisData.H,
    NaturalAxisData.U, NaturalAxisData.d]
  fun_prop (disch := first | exact fun x => hn x.2.2 | exact hn _ | positivity)

def referencePair {h j σ : ℝ} {P0 : ℝ → ℝ} (v : CoefficientFamily h j σ P0) :
    CoefficientPair v.epsilon :=
  referenceCoefficients window v.epsilon_pos (v.elements .chi) v.axisData

def referenceRemainder {h j σ : ℝ} {P0 : ℝ → ℝ} (v : CoefficientFamily h j σ P0)
    (p : entranceSet) : ℝ :=
  sourceRemainder h j σ p 0 (sourceJets v.epsilon_pos (referencePair v) p)

theorem reference_phiY_zero {h j σ} {P0} (v : CoefficientFamily h j σ P0)
    (p : entranceSet) (hchi : NaturalAxisData.chi h j σ p.val.2 = 0) :
    sourceJets v.epsilon_pos (referencePair v) p 1 = 0 := by
  have hp := entrance_mem_strip p.property
  have hη : p.val.2 ∈ window.interval := ⟨hp.2.1.le, hp.2.2.le⟩
  change AxisEvaluation.mixedSeries window v.epsilon (referencePair v).1 1 0 p.val = 0
  rw [← partialY_profile window v.epsilon_pos (referencePair v).1 hp]
  unfold partialY referencePair
  rw [AxisReference.referenceCoefficients_deriv_Y_eq window v.epsilon_pos
    (v.elements .chi) v.axisData v.compatible hη]
  rw [v.value .chi hη]
  change deriv (AxisSeries.profile (NaturalAxisData.chi h j σ p.val.2)) p.val.1 = 0
  rw [hchi, AxisSeries.deriv_profile]
  simp

theorem referenceRemainder_continuous {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) (hσ : 0 < σ) : Continuous (referenceRemainder v) := by
  let m : entranceSet → (ℝ × ℝ) × (ℝ × (Fin 6 → ℝ)) :=
    fun p => (p.val, (0, sourceJets v.epsilon_pos (referencePair v) p.val))
  have hc := (sourceRemainder_continuous h j hσ).comp (continuous_subtype_val.prodMk (continuous_const.prodMk (sourceJets_continuous v.epsilon_pos (referencePair v))) : Continuous m)
  exact hc

theorem chi_continuous h j {σ} (hσ : 0 < σ) :
    Continuous (NaturalAxisData.chi h j σ) := by
  have hH := (NaturalAxisData.H_contDiff h j).continuous
  apply (hH.fun_pow 2).div ((hH.fun_pow 2).fun_add continuous_const)
  intro η
  positivity

theorem reference_source_absorption {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) (hsmall : NaturalAxisRange.Parameters h j)
    (hσ : 0 < σ) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ p,
      27 / 10 < Λ * ((1 / 20 : ℝ) * NaturalAxisData.L h p.val.2 *
        NaturalAxisData.chi h j σ p.val.2) + referenceRemainder v p := by
  have hL : Continuous (NaturalAxisData.L h) := by unfold NaturalAxisData.L; fun_prop
  apply compact_absorption _ _
    ((continuous_const.mul (hL.comp (continuous_snd.comp continuous_subtype_val))).mul
      ((chi_continuous h j hσ).comp (continuous_snd.comp continuous_subtype_val)))
    (referenceRemainder_continuous v hσ)
  · intro p
    exact mul_nonneg
      (mul_nonneg (by norm_num) (NaturalAxisRange.L_pos hsmall p.property.2).le)
      (NaturalAxisData.chi_bounds h j hσ _).1
  · intro p hp
    have hB : (1 / 20 : ℝ) * NaturalAxisData.L h p.val.2 ≠ 0 :=
      mul_ne_zero (by norm_num) (NaturalAxisRange.L_pos hsmall p.property.2).ne'
    have hA := (mul_eq_zero.1 hp).resolve_left hB
    rw [(fun {h j σ : ℝ} {P0 : ℝ → ℝ}
      (v : CoefficientFamily h j σ P0) (hσ : 0 < σ) (p : entranceSet)
      (hA : NaturalAxisData.chi h j σ p.val.2 = 0) ↦ show referenceRemainder v p = -NaturalAxisData.W h j p.val.2 -
        h * (1 - 2 * p.val.2 * NaturalAxisData.U j p.val.2) by
        have hH := chi_zero_imp_H_zero h j hσ hA
        have hk := gradient_zero_of_chi_zero h j hσ hA
        have hy := reference_phiY_zero v p hA
        simp only [referenceRemainder, sourceRemainder, zero_mul, add_zero, sub_zero,
          hH, hk, hy, mul_zero, zero_div, mul_one]) v hσ p hA]
    linarith [base_source_lower hsmall p.property.2]

def perturbationSource {h j σ : ℝ} {P0 : ℝ → ℝ} (v : CoefficientFamily h j σ P0)
    (q : entranceSet × (ℝ × (Fin 6 → ℝ))) : ℝ :=
  sourceRemainder h j σ q.1 q.2.1 (sourceJets v.epsilon_pos (referencePair v) q.1 + q.2.2)

theorem perturbationSource_continuous {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) (hσ : 0 < σ) : Continuous (perturbationSource v) := by
  let m : entranceSet × (ℝ × (Fin 6 → ℝ)) → (ℝ × ℝ) × (ℝ × (Fin 6 → ℝ)) :=
    fun q => (q.1.val, (q.2.1,
      sourceJets v.epsilon_pos (referencePair v) q.1.val + q.2.2))
  have hc := (sourceRemainder_continuous h j hσ).comp ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_fst.comp continuous_snd).prodMk (((sourceJets_continuous v.epsilon_pos (referencePair v)).comp continuous_fst).add (continuous_snd.comp continuous_snd))) : Continuous m)
  exact hc

/-- The finite-dimensional source correction converges uniformly, using the
proved evaluation operator bounds and the actual coefficient-space norm error. -/
theorem sourceRemainder_uniform_limit {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) (hσ : 0 < σ) {K} (hK : 0 ≤ K) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ x,
      ‖x - referencePair v‖ ≤ K / (2 * Λ) → ∀ p : entranceSet,
        |sourceRemainder h j σ p (1 / Λ) (sourceJets v.epsilon_pos x p) -
          referenceRemainder v p| < 1 / 10 := by
  obtain ⟨δ, hδ, hδF⟩ := compact_small_perturbation (perturbationSource v)
    (perturbationSource_continuous v hσ) (by norm_num : (0 : ℝ) < 1 / 10)
  let J := sourceJetConstant v.epsilon
  have hJ : 0 < J := sourceJetConstant_pos v.epsilon_pos
  let M := 1 + (1 + J * K) / δ
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro Λ hΛ x hx p
  have hΛpos : 0 < Λ := hM.trans_le hΛ
  have hA : (1 + J * K) / δ < Λ := by dsimp [M] at hΛ; linarith
  have hE := (div_lt_iff₀ hδ).1 hA
  have hD : |1 / Λ| < δ := by
    rw [abs_of_pos (one_div_pos.2 hΛpos), div_lt_iff₀ hΛpos]
    linarith [mul_nonneg hJ.le hK]
  have hB : ‖sourceJets v.epsilon_pos x p -
      sourceJets v.epsilon_pos (referencePair v) p‖ < δ := by
    apply (sourceJets_sub_bound v.epsilon_pos x (referencePair v) p.property).trans_lt
    apply (mul_le_mul_of_nonneg_left hx hJ.le).trans_lt
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * Λ)]
    linarith [mul_nonneg hJ.le hK]
  have hC : ‖((1 / Λ), sourceJets v.epsilon_pos x p -
      sourceJets v.epsilon_pos (referencePair v) p)‖ < δ := by
    simpa [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using And.intro hD hB
  have h := hδF p ((1 / Λ), sourceJets v.epsilon_pos x p -
    sourceJets v.epsilon_pos (referencePair v) p) hC
  simpa [perturbationSource, Prod.fst_zero, Prod.snd_zero, add_zero,
    add_sub_cancel, referenceRemainder] using h

/-- The exact coefficient-space approximation gives the desired quantitative
source bound after one common large-scale choice. -/
theorem source_uniform_lower {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) (hsmall : NaturalAxisRange.Parameters h j)
    (hσ : 0 < σ) {K} (hK : 0 ≤ K) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ x,
      ‖x - referencePair v‖ ≤ K / (2 * Λ) → ∀ p : entranceSet,
        (19 / 20 : ℝ) * NaturalAxisData.L h p.val.2 * Λ *
            NaturalAxisData.chi h j σ p.val.2 + 5 / 2 <
          NaturalAxisData.L h p.val.2 * Λ * NaturalAxisData.chi h j σ p.val.2 +
            sourceRemainder h j σ p (1 / Λ) (sourceJets v.epsilon_pos x p) := by
  obtain ⟨M₁, hM₁, hA⟩ := reference_source_absorption v hsmall hσ
  obtain ⟨M₂, hM₂, hB⟩ := sourceRemainder_uniform_limit v hσ hK
  refine ⟨max M₁ M₂, hM₁.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ x hx p
  have hC := hA Λ ((le_max_left _ _).trans hΛ) p
  have he := (abs_lt.1 (hB Λ ((le_max_right _ _).trans hΛ) x hx p)).1
  linarith

theorem angularProfile_radial_log_derivative {a} {Λ}
    {Φ} (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
    {p} (hp : p ∈ domain Λ) (ha : a p.2 ≠ 0)
    (_hval : Φ (rescalePoint Λ p) ≠ 0) :
    p.1 * partialY (angularProfile a Λ Φ) p / angularProfile a Λ Φ p =
      (rescalePoint Λ p).1 * partialY Φ (rescalePoint Λ p) / Φ (rescalePoint Λ p) := by
  rw [angularProfile_partialY hΦ a Λ hp]
  change p.1 * (a p.2 * Λ * partialY Φ (rescalePoint Λ p)) /
    (a p.2 * Φ (rescalePoint Λ p)) =
      (Λ * p.1) * partialY Φ (rescalePoint Λ p) / Φ (rescalePoint Λ p)
  rw [show p.1 * (a p.2 * Λ * partialY Φ (rescalePoint Λ p)) =
      a p.2 * ((Λ * p.1) * partialY Φ (rescalePoint Λ p)) by ring]
  exact mul_div_mul_left _ _ ha

theorem angularProfile_parameter_log_derivative {a} {Λ κ}
    {Φ} (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
    {p} (hp : p ∈ domain Λ) (ha : a p.2 ≠ 0)
    (hval : Φ (rescalePoint Λ p) ≠ 0)
    (had : HasDerivAt a ((Λ * κ) * a p.2) p.2) :
    partialEta (angularProfile a Λ Φ) p / angularProfile a Λ Φ p =
      Λ * κ + partialEta Φ (rescalePoint Λ p) / Φ (rescalePoint Λ p) := by
  rw [angularProfile_partialEta hΦ Λ hp had]
  simp [angularProfile, pullback]
  field_simp

theorem sourceJets_eq {ε} hε x
    {p} (hp : p ∈ AxisEvaluation.strip window 20) :
    sourceJets hε x p =
      ![AxisEvaluation.profile window ε x.1 p,
        partialY (AxisEvaluation.profile window ε x.1) p,
        partialEta (AxisEvaluation.profile window ε x.1) p,
        AxisEvaluation.profile window ε x.2 p,
        AxisEvaluation.profile window ε (AxisOperators.average window hε x.2) p,
        partialEta (AxisEvaluation.profile window ε (AxisOperators.average window hε x.2)) p] := by
  simp [sourceJets, partialY_profile window hε _ hp,
    partialEta_profile window hε _ hp, AxisEvaluation.mixedSeries_zero]

noncomputable def angularField (h j σ Λ C : ℝ) {ε : ℝ} (x : CoefficientPair ε) :
    ℝ × ℝ → ℝ := angularProfile (realAmplitude h j σ Λ C) Λ
      (AxisEvaluation.profile window ε x.1)

noncomputable def axialField (j Λ : ℝ) {ε : ℝ} (x : CoefficientPair ε) :
    ℝ × ℝ → ℝ := affineProfile (NaturalAxisData.U j) (1 / Λ) Λ
      (AxisEvaluation.profile window ε x.2)

noncomputable def averageField (j Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : CoefficientPair ε) :
    ℝ × ℝ → ℝ := affineProfile (NaturalAxisData.U j) (1 / Λ) Λ
      (AxisEvaluation.profile window ε (AxisOperators.average window hε x.2))

theorem reference_u_derivative {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) {p} (hη : p.2 ∈ window.interval) :
    partialY (AxisEvaluation.profile window v.epsilon (referencePair v).2) p =
      -NaturalAxisData.Z h j P0 p.2 / (2 * NaturalAxisData.L h p.2) := by
  unfold partialY
  rw [(show (fun Y => AxisEvaluation.profile window v.epsilon (referencePair v).2
      (Y, p.2)) = fun Y => -(Y * NaturalAxisData.Z h j P0 p.2 /
        (2 * NaturalAxisData.L h p.2)) by
      funext Y
      exact (fun {h j σ : ℝ} {P0 : ℝ → ℝ}
        (v : CoefficientFamily h j σ P0) Y {η : ℝ} (hη : η ∈ window.interval) ↦ show AxisEvaluation.profile window v.epsilon (referencePair v).2 (Y, η) =
          -(Y * NaturalAxisData.Z h j P0 η / (2 * NaturalAxisData.L h η)) by
          let A := AxisOperators.product window v.epsilon_pos
            (v.elements .inverseL) (v.elements .zStar)
          have hA : RadiallyConstant window v.epsilon A := by
            intro n hn t ht
            rw [coefficient_product_constant window v.epsilon_pos _ _
              (v.radiallyConstant .inverseL) n ht, v.radiallyConstant .zStar n hn t ht, mul_zero]
          change AxisEvaluation.profile window v.epsilon
            (-(1 / 2 : ℝ) • AxisOperators.regularInverse window v.epsilon_pos 1 (by norm_num) A)
              (Y, η) = _
          rw [profile_smul, (fun {ε : ℝ} hε
              A (hA : RadiallyConstant window ε A)
              Y {η : ℝ} (hη : η ∈ window.interval) ↦ show AxisEvaluation.profile window ε (AxisOperators.regularInverse window hε 1 (by norm_num) A)
                (Y, η) = Y * inputValue window ε A η by
              let J := AxisOperators.regularInverse window hε 1 (by norm_num) A
              have hD : AxisCoefficientSpace.coefficient window (AxisWeightEstimates.weight ε) J 0 η = 0 :=
                AxisOperators.jet_regularInverse_zero window hε 1 (by norm_num) A 0 hη
              have hC (n : ℕ) :
                  AxisCoefficientSpace.coefficient window (AxisWeightEstimates.weight ε) J (n + 1) η =
                    AxisCoefficientSpace.coefficient window (AxisWeightEstimates.weight ε) A n η /
                      AxisWeightEstimates.radialDivisor 1 n :=
                AxisOperators.jet_regularInverse_succ window hε 1 (by norm_num) A n 0 hη
              change (∑' n, Y ^ n *
                AxisCoefficientSpace.coefficient window (AxisWeightEstimates.weight ε) J n η) = _
              rw [tsum_eq_single 1]
              · simp_all [inputValue, AxisWeightEstimates.radialDivisor]
              · intro n hn
                cases n with
                | zero => simp [hD]
                | succ n =>
                  rw [hC]
                  have hn0 : n ≠ 0 := by omega
                  rw [hA n hn0 η hη, zero_div, mul_zero]) v.epsilon_pos A hA Y hη]
          have hB : inputValue window v.epsilon A η =
              (NaturalAxisData.L h η)⁻¹ * NaturalAxisData.Z h j P0 η := by
            change AxisCoefficientSpace.coefficient window (AxisWeightEstimates.weight v.epsilon) A 0 η = _
            rw [coefficient_product_constant window v.epsilon_pos _ _
              (v.radiallyConstant .inverseL) 0 hη]
            change inputValue window v.epsilon (v.elements .inverseL) η *
              inputValue window v.epsilon (v.elements .zStar) η = _
            rw [v.value .inverseL hη, v.value .zStar hη]
            rfl
          rw [hB]
          simp [div_eq_mul_inv, mul_inv_rev]
          ring) v Y hη)]
  convert! (((hasDerivAt_id p.1).mul_const (NaturalAxisData.Z h j P0 p.2)).div_const
    (2 * NaturalAxisData.L h p.2)).neg.deriv using 1
  simp [neg_div]

theorem coefficient_phi_lower {h j σ Λ K} {P0}
    (v : CoefficientFamily h j σ P0) (hσ : 0 < σ) (hK : 0 ≤ K)
    (hscale : AxisReference.stabilityScale v.epsilon K ≤ Λ)
    x (hx : ‖x - referencePair v‖ ≤ K / (2 * Λ))
    {Y η} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 41 / 10)
    (hη : η ∈ Ioo window.left window.right) :
    1 / 8 < AxisEvaluation.profile window v.epsilon x.1 (Y, η) := by
  have hA := uniformMixedError_of_norm window v.epsilon_pos x (referencePair v)
    (K / (2 * Λ)) hx
  apply AxisReference.positive_of_uniformMixedError window v.epsilon_pos
    (v.elements .chi) v.axisData v.compatible hK hscale hA hY0 hY1 hη
  · rw [v.value .chi ⟨hη.1.le, hη.2.le⟩]
    exact (NaturalAxisData.chi_bounds h j hσ η).1
  · rw [v.value .chi ⟨hη.1.le, hη.2.le⟩]
    exact (NaturalAxisData.chi_bounds h j hσ η).2.le

/-- The quantitative source inequality is proved for every actual
coefficient-space profile in the solver's error ball. The scale is chosen
before the normalization `C`. -/
theorem actual_source_lower {h j σ} {P0}
    (d : AnalyticInputs h j σ P0) (hsmall : NaturalAxisRange.Parameters h j)
    (hσ : 0 < σ) {K} (hK : 0 ≤ K) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ C, 0 < C →
      ∀ x,
        ‖x - referencePair d.coefficients‖ ≤ K / (2 * Λ) →
        ∀ p, rescalePoint Λ p ∈ entranceSet →
          (19 / 20 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 5 / 2 <
            Sq h (angularField h j σ Λ C x) (axialField j Λ x)
              (averageField j Λ d.coefficients.epsilon_pos x) p := by
  obtain ⟨M, hM, hD⟩ := source_uniform_lower d.coefficients hsmall hσ hK
  refine ⟨max M (AxisReference.stabilityScale d.coefficients.epsilon K),
    hM.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ C hC x hx p hp
  have hA := coefficient_phi_lower d.coefficients hσ hK
    ((le_max_right _ _).trans hΛ) x hx hp.1.1 hp.1.2 (original_interval_interior hp.2)
  rw [(fun {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
      (d : AnalyticInputs h j σ P0) x
      (hΛ : 0 < Λ) (hC : 0 < C) {p : ℝ × ℝ} (hp : p ∈ domain Λ)
      (hA : 1 / 8 ≤ AxisEvaluation.profile window d.coefficients.epsilon x.1
        (rescalePoint Λ p)) ↦ show Sq h (angularField h j σ Λ C x) (axialField j Λ x)
          (averageField j Λ d.coefficients.epsilon_pos x) p =
        NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 +
          sourceRemainder h j σ (rescalePoint Λ p) (1 / Λ)
            (sourceJets d.coefficients.epsilon_pos x (rescalePoint Λ p)) by
      rw [sourceJets_eq d.coefficients.epsilon_pos x hp]
      exact (fun {h j σ Λ : ℝ} P0 {a : ℝ → ℝ}
          {Φ u B : ℝ × ℝ → ℝ}
          (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
          (hB : ContDiffOn ℝ ∞ B (AxisEvaluation.strip window 20))
          (hΛ : Λ ≠ 0) {p : ℝ × ℝ} (hp : p ∈ domain Λ) (ha : a p.2 ≠ 0)
          (hA : 1 / 8 ≤ Φ (rescalePoint Λ p))
          (had : HasDerivAt a ((Λ * realGradient h j σ p.2) * a p.2) p.2) ↦ show Sq h (angularProfile a Λ Φ)
            (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u)
            (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ B) p =
            NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 +
              sourceRemainder h j σ (rescalePoint Λ p) (1 / Λ)
                ![Φ (rescalePoint Λ p), partialY Φ (rescalePoint Λ p),
                  partialEta Φ (rescalePoint Λ p), u (rescalePoint Λ p),
                  B (rescalePoint Λ p), partialEta B (rescalePoint Λ p)] by
          have hφ : Φ (rescalePoint Λ p) ≠ 0 := by linarith
          unfold Sq
          rw [angularProfile_radial_log_derivative hΦ hp ha hφ,
            angularProfile_parameter_log_derivative hΦ hp ha hφ had,
            transportW_reconstruct (σ := σ) P0 hB hp, transportH_reconstruct h j σ Λ P0 u p]
          dsimp only [sourceRemainder]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            max_eq_right hA, reconstructedH, reconstructedW, actualData,
            affineProfile, pullback]
          dsimp only [rescalePoint]
          dsimp only [rescalePoint] at hA hφ
          apply (fun {Λ L χ Hs κ d u W h η U Y φ φY φEta : ℝ}
              (hΛ : Λ ≠ 0) hφ (hE : Hs * κ = -L * χ) ↦ show -W * (1 + Y * φY / φ) - h * (1 - 2 * η * U) -
                (Hs + (1 / Λ) * d * u) * (Λ * κ + φEta / φ) =
                L * Λ * χ + (-W * (1 + Y * φY / φ) - h * (1 - 2 * η * U) -
                  (Hs + (1 / Λ) * d * u) * (φEta / φ) - d * u * κ) by
              calc
                _ = (-W * (1 + Y * φY / φ) - h * (1 - 2 * η * U) -
                    (Hs + (1 / Λ) * d * u) * (φEta / φ) - d * u * κ) - Λ * (Hs * κ) := by
                  field_simp ; ring
                _ = _ := by rw [hE]; ring) hΛ hφ (gradient_identity h j σ p.2)) P0
        (AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos x.1)
        (AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos _)
        hΛ.ne' hp (realAmplitude_pos h j σ Λ hC p.2).ne' hA
        (d.realAmplitude_hasDerivAt Λ C ⟨hp.2.1.le, hp.2.2.le⟩)) d x (hM.trans_le ((le_max_left _ _).trans hΛ) : 0 < Λ) hC (entrance_mem_strip hp) hA.le]
  exact hD Λ ((le_max_left _ _).trans hΛ) x hx ⟨rescalePoint Λ p, hp⟩

theorem axialField_partialY {j Λ ε} (hε : 0 < ε) (hΛ : Λ ≠ 0)
    x {p} (hp : p ∈ domain Λ) :
    partialY (axialField j Λ x) p =
      partialY (AxisEvaluation.profile window ε x.2) (rescalePoint Λ p) := by grind [axialField, one_div_mul_cancel hΛ, one_mul, affineProfile_partialY, AxisEvaluation.profile_smooth, one_div_mul_cancel]

/-- The actual axial slope converges uniformly to the explicitly computed
reference slope, with the coefficient-space error constant. -/
theorem ns_error {h j σ Λ K} {P0}
    (v : CoefficientFamily h j σ P0) (hΛ : 0 < Λ) (_hK : 0 ≤ K)
    x (hx : ‖x - referencePair v‖ ≤ K / (2 * Λ))
    {p} (hp : rescalePoint Λ p ∈ entranceSet)
    (hL : NaturalAxisData.L h p.2 ≠ 0) :
    |ns (axialField j Λ x) p - NaturalAxisData.Z h j P0 p.2 / NaturalAxisData.L h p.2| ≤
      AxisEvaluation.jetBound v.epsilon 5 1 0 * K / Λ := by
  let q := rescalePoint Λ p
  have hq : q ∈ AxisEvaluation.strip window 20 := entrance_mem_strip hp
  have hA : |partialY (AxisEvaluation.profile window v.epsilon x.2) q -
      partialY (AxisEvaluation.profile window v.epsilon (referencePair v).2) q| ≤
        AxisEvaluation.jetBound v.epsilon 5 1 0 * (K / (2 * Λ)) := by
    rw [partialY_profile window v.epsilon_pos _ hq, partialY_profile window v.epsilon_pos _ hq]
    exact (AxisEvaluation.mixedSeries_sub_bound window v.epsilon_pos
      (by norm_num) (by norm_num) x.2 (referencePair v).2 1 0 (entrance_abs_le_five hp)).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le (x - referencePair v)).trans hx)
        (AxisEvaluation.jetBound_nonneg v.epsilon_pos (by norm_num) 1 0))
  have heq : ns (axialField j Λ x) p - NaturalAxisData.Z h j P0 p.2 / NaturalAxisData.L h p.2 =
      -2 * (partialY (AxisEvaluation.profile window v.epsilon x.2) q -
        partialY (AxisEvaluation.profile window v.epsilon (referencePair v).2) q) := by
    rw [ns, axialField_partialY v.epsilon_pos hΛ.ne' x hq,
      reference_u_derivative v ⟨hq.2.1.le, hq.2.2.le⟩]
    dsimp [q, rescalePoint]
    field_simp ; ring
  rw [heq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  calc
    2 * |partialY (AxisEvaluation.profile window v.epsilon x.2) q -
        partialY (AxisEvaluation.profile window v.epsilon (referencePair v).2) q| ≤
      2 * (AxisEvaluation.jetBound v.epsilon 5 1 0 * (K / (2 * Λ))) :=
        mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = AxisEvaluation.jetBound v.epsilon 5 1 0 * K / Λ := by field_simp

theorem L_le_one {h j} (hsmall : NaturalAxisRange.Parameters h j) η :
    NaturalAxisData.L h η ≤ 1 := by
  unfold NaturalAxisData.L
  nlinarith [mul_nonneg hsmall.h_pos.le (sq_nonneg η)]

noncomputable def profileBound {h j σ : ℝ} {P0 : ℝ → ℝ}
    (v : CoefficientFamily h j σ P0) : ℝ :=
  1 + AxisEvaluation.jetBound v.epsilon 5 0 0 * (‖referencePair v‖ + 1)

theorem profileBound_pos {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) : 0 < profileBound v := by
  have hb := AxisEvaluation.jetBound_nonneg v.epsilon_pos (by norm_num : (1 : ℝ) ≤ 5) 0 0
  unfold profileBound
  positivity

theorem coefficient_profile_le {h j σ} {P0}
    (v : CoefficientFamily h j σ P0) x
    (hx : ‖x - referencePair v‖ ≤ 1) {p} (hp : |p.1| ≤ 5) :
    |AxisEvaluation.profile window v.epsilon x.1 p| ≤ profileBound v := by
  have hn : ‖x‖ ≤ ‖referencePair v‖ + 1 := by
    have heq : x = (x - referencePair v) + referencePair v := by apply ((sub_add_cancel x (referencePair v)).symm)
    calc
      ‖x‖ = ‖(x - referencePair v) + referencePair v‖ := congrArg norm heq
      _ ≤ ‖x - referencePair v‖ + ‖referencePair v‖ := norm_add_le _ _
      _ ≤ ‖referencePair v‖ + 1 := by linarith
  have hb := AxisEvaluation.mixedSeries_bound window v.epsilon_pos
    (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < 20) x.1 0 0 hp
  rw [AxisEvaluation.mixedSeries_zero, Real.norm_eq_abs] at hb
  apply hb.trans
  have he := mul_le_mul_of_nonneg_left ((norm_fst_le x).trans hn)
    (AxisEvaluation.jetBound_nonneg v.epsilon_pos (by norm_num : (1 : ℝ) ≤ 5) 0 0)
  unfold profileBound
  linarith

theorem realAmplitude_le_threshold {h j σ Λ C} {P0}
    (d : AnalyticInputs h j σ P0) (hΛ : 0 ≤ Λ) (hC : 0 < C)
    {η} (hη : η ∈ window.interval) :
    realAmplitude h j σ Λ C η ≤ d.normalizationThreshold Λ / C := by
  apply div_le_div_of_nonneg_right _ hC.le
  apply Real.exp_le_exp.2
  apply mul_le_mul_of_nonneg_left _ hΛ
  have h := AnalyticCoefficientBounds.re_le_realPartSup d.isCompact
    d.phase_analytic.continuousOn (d.real_mem_compact hη)
  simpa [axisPhase_ofReal, Complex.ofReal_re] using h

/-- The normalization threshold is selected only after the scale. It
retains the analytic-amplitude threshold and supplies a uniform small
swirl bound without changing any coefficient-space constants. -/
noncomputable def entranceNormalization {h j σ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (Λ δ : ℝ) : ℝ :=
  d.normalizationThreshold Λ * (1 + 100 * Λ * profileBound d.coefficients / δ)

theorem entranceNormalization_ge {h j σ Λ δ} {P0}
    (d : AnalyticInputs h j σ P0) (hΛ : 0 < Λ) (hδ : 0 < δ) :
    d.normalizationThreshold Λ ≤ entranceNormalization d Λ δ := by
  have hT : 0 < d.normalizationThreshold Λ := Real.exp_pos _
  have hB := profileBound_pos d.coefficients
  unfold entranceNormalization
  nlinarith [div_nonneg (by positivity : 0 ≤ 100 * Λ * profileBound d.coefficients) hδ.le]

theorem angularField_small {h j σ Λ C δ} {P0}
    (d : AnalyticInputs h j σ P0) (hΛ : 0 < Λ) (hδ : 0 < δ)
    (hC : entranceNormalization d Λ δ ≤ C)
    x (hx : ‖x - referencePair d.coefficients‖ ≤ 1)
    {p} (hp : rescalePoint Λ p ∈ entranceSet) :
    100 * Λ * angularField h j σ Λ C x p ≤ δ := by
  have hT : 0 < d.normalizationThreshold Λ := Real.exp_pos _
  have hA : 0 < C := hT.trans_le ((entranceNormalization_ge d hΛ hδ).trans hC)
  have hB := profileBound_pos d.coefficients
  have ha := realAmplitude_le_threshold d hΛ.le hA
    (show p.2 ∈ window.interval from
      ⟨(original_interval_interior hp.2).1.le, (original_interval_interior hp.2).2.le⟩)
  have hφ := (le_abs_self (AxisEvaluation.profile window d.coefficients.epsilon x.1
      (rescalePoint Λ p))).trans (coefficient_profile_le d.coefficients x hx (entrance_abs_le_five hp))
  have hf : angularField h j σ Λ C x p ≤ d.normalizationThreshold Λ / C *
      profileBound d.coefficients := (mul_le_mul_of_nonneg_left hφ (realAmplitude_pos h j σ Λ hA p.2).le).trans
      (mul_le_mul_of_nonneg_right ha hB.le)
  apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 100 * Λ)).trans
  apply (mul_le_mul_iff_left₀ hA).1
  rw [(by field_simp : 100 * Λ * (d.normalizationThreshold Λ / C * profileBound d.coefficients) * C = 100 * Λ * d.normalizationThreshold Λ * profileBound d.coefficients)]
  have hc' : d.normalizationThreshold Λ *
      (δ + 100 * Λ * profileBound d.coefficients) ≤ C * δ := by
    have hh := mul_le_mul_of_nonneg_right hC hδ.le
    have hid : entranceNormalization d Λ δ * δ = d.normalizationThreshold Λ *
        (δ + 100 * Λ * profileBound d.coefficients) := by
      unfold entranceNormalization
      field_simp
    rwa [hid] at hh
  linarith [mul_pos hT hδ]

/-- A natural profile with its actual coefficient-space witness retained.
The witness supplies all radial and parameter jet bounds needed by later
continuation estimates. -/
structure CoefficientProfile {h j σ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (Λ C : ℝ) where
  family : ProfileFamily d Λ C
  coefficients : CoefficientPair d.coefficients.epsilon
  phi_eq : family.phi = AxisEvaluation.profile window d.coefficients.epsilon coefficients.1
  u_eq : family.u = AxisEvaluation.profile window d.coefficients.epsilon coefficients.2
  average_eq : family.average = AxisEvaluation.profile window d.coefficients.epsilon
    (AxisOperators.average window d.coefficients.epsilon_pos coefficients.2)
  norm_ball : ‖coefficients - referencePair d.coefficients‖ ≤ 1
  norm_error : ‖coefficients - referencePair d.coefficients‖ ≤ profileErrorConstant d / (2 * Λ)
  scaled : IsScaledSolution window (actualData h j σ P0) (1 / Λ)
    (realAmplitude h j σ Λ C) family.phi family.u family.average family.pressure

theorem CoefficientProfile.f_eq {h j σ Λ C} {P0}
    {d : AnalyticInputs h j σ P0} (F : CoefficientProfile d Λ C) :
    F.family.f = angularField h j σ Λ C F.coefficients := by simp [ProfileFamily.f, angularField, F.phi_eq]

theorem CoefficientProfile.U_eq {h j σ Λ C} {P0}
    {d : AnalyticInputs h j σ P0} (F : CoefficientProfile d Λ C) :
    F.family.U = axialField j Λ F.coefficients := by simp [ProfileFamily.U, axialField, F.u_eq]

theorem CoefficientProfile.Ubar_eq {h j σ Λ C} {P0}
    {d : AnalyticInputs h j σ P0} (F : CoefficientProfile d Λ C) :
    F.family.Ubar = averageField j Λ d.coefficients.epsilon_pos F.coefficients := by simp [ProfileFamily.Ubar, averageField, F.average_eq]

theorem profileErrorConstant_nonneg {h j σ} {P0}
    (d : AnalyticInputs h j σ P0) : 0 ≤ profileErrorConstant d :=
  errorConstant_nonneg window d.coefficients.epsilon_pos (d.coefficients.elements .chi)
    d.coefficients.axisData d.amplitudeBound d.amplitudeBound_nonneg

/-- The fixed-point theorem constructs the retained witness uniformly
throughout the full allowed normalization range. -/
theorem exists_coefficientProfile {h j σ} {P0}
    (d : AnalyticInputs h j σ P0) (hsmall : NaturalAxisRange.Parameters h j)
    (hσ : 0 < σ) (hP0 : ContDiff ℝ ∞ P0) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ C,
      d.normalizationThreshold Λ ≤ C → Nonempty (CoefficientProfile d Λ C) := by
  let v := d.coefficients
  let K := profileErrorConstant d
  have hK : 0 ≤ K := profileErrorConstant_nonneg d
  obtain ⟨M, hM, hex⟩ := AxisContraction.natural_axis_profiles window v.epsilon_pos
    (v.elements .chi) v.axisData d.amplitudeBound d.amplitudeBound_nonneg
  refine ⟨max M (AxisReference.stabilityScale v.epsilon K),
    hM.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ C hC
  have hΛpos : 0 < Λ := hM.trans_le ((le_max_left _ _).trans hΛ)
  have hD : AxisReference.stabilityScale v.epsilon K ≤ Λ := (le_max_right _ _).trans hΛ
  have hE : 0 < C := (Real.exp_pos _).trans_le hC
  obtain ⟨a, ha, hG, hF⟩ := d.uniformAmplitude Λ hΛpos.le C hC
  obtain ⟨x, hH, hB, hφ, hu, _, _⟩ := hex Λ ((le_max_left _ _).trans hΛ) a ha
  change ‖x - referencePair v‖ ≤ K / (2 * Λ) at hB
  have hs := integrated_solution window v.epsilon_pos (v.elements .chi) v.axisData v.compatible
    (1 / Λ) (1 / (2 * Λ)) (by field_simp : 2 * (1 / (2 * Λ)) = 1 / Λ) a hG x hφ hu
  have hs' := materialize_scaled v a hF hs
  have he := uniformMixedError_of_norm window v.epsilon_pos x (referencePair v) (K / (2 * Λ)) hB
  have hA (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) (41 / 10))
      (η : ℝ) (hη : η ∈ Ioo window.left window.right) :
      1 / 8 < AxisEvaluation.profile window v.epsilon x.1 (Y, η) :=
    coefficient_phi_lower v hσ hK hD x hB hY.1 hY.2 hη
  let F : ProfileFamily d Λ C := {
    phi := AxisEvaluation.profile window v.epsilon x.1
    u := AxisEvaluation.profile window v.epsilon x.2
    average := AxisEvaluation.profile window v.epsilon (AxisOperators.average window v.epsilon_pos x.2)
    pressure := AxisEvaluation.profile window v.epsilon (pressureCoefficient window v.epsilon_pos a x.1)
    natural := reconstruct_solution hsmall hΛpos hP0 (amplitude_smooth d Λ C)
      (fun η hη => d.realAmplitude_hasDerivAt Λ C ⟨hη.1.le, hη.2.le⟩) hs'
    mixed_error := he
    positive := by
      intro p hp hY0 hY1
      exact mul_pos (realAmplitude_pos h j σ Λ hE p.2)
        (lt_trans (by norm_num) (hA (Λ * p.1) ⟨hY0, hY1⟩ p.2 hp.2))
    slope := by
      intro η hη hI
      rw [angularProfile_log_slope_at_four hΛpos hs.phi_smooth hη
        (realAmplitude_pos h j σ Λ hE η)
        (lt_trans (by norm_num) (hA 4 (by norm_num) η hη))]
      apply AxisReference.log_slope_of_uniformMixedError window v.epsilon_pos
        (v.elements .chi) v.axisData v.compatible hK hD he hη
      · rw [v.value .chi ⟨hη.1.le, hη.2.le⟩]
        exact hI
      · rw [v.value .chi ⟨hη.1.le, hη.2.le⟩]
        exact (NaturalAxisData.chi_bounds h j hσ η).2.le }
  exact ⟨{
    family := F
    coefficients := x
    phi_eq := rfl
    u_eq := rfl
    average_eq := rfl
    norm_ball := hH
    norm_error := hB
    scaled := hs'
  }⟩

theorem CoefficientProfile.p1_pos {h j σ Λ C} {P0}
    {d : AnalyticInputs h j σ P0} (F : CoefficientProfile d Λ C)
    (hsmall : NaturalAxisRange.Parameters h j) (hΛ : 0 < Λ)
    (hsource : ∀ p, rescalePoint Λ p ∈ entranceSet →
      0 < Sq h F.family.f F.family.U F.family.Ubar p)
    {p} (hp : rescalePoint Λ p ∈ entranceSet) (hX : 0 < p.1) :
    0 < p1 F.family.f p := by
  have hA (X : ℝ) (hX' : X ∈ Icc (0 : ℝ) p.1) :
      rescalePoint Λ (X, p.2) ∈ entranceSet :=
    ⟨⟨mul_nonneg hΛ.le hX'.1, (mul_le_mul_of_nonneg_left hX'.2 hΛ.le).trans hp.1.2⟩, hp.2⟩
  apply (fun {h j Λ R η : ℝ} {P0 a : ℝ → ℝ}
      {f U V Pr : ℝ × ℝ → ℝ}
      (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
      (hΛ : 0 < Λ) (hR : 0 < R) (hYR : Λ * R ≤ 41 / 10)
      (hη : η ∈ Icc (-1 : ℝ) 1) (hL : 0 < NaturalAxisData.L h η)
      (hB : ∀ X ∈ Icc (0 : ℝ) R, 0 < f (X, η))
      (hsource : ∀ X ∈ Icc (0 : ℝ) R, 0 < Sq h f U V (X, η)) ↦ show 0 < p1 f (R, η) by
      have hD (X : ℝ) (hX : X ∈ Icc (0 : ℝ) R) : (X, η) ∈ domain Λ :=
        (fun {Λ X η : ℝ}
          hY0 hY1
          hη ↦ (entrance_mem_strip ⟨⟨hY0, hY1⟩, hη⟩ : (X, η) ∈ domain Λ)) (mul_nonneg hΛ.le hX.1)
          ((mul_le_mul_of_nonneg_left hX.2 hΛ.le).trans hYR) hη
      have hH (X : ℝ) (hX : X ∈ Icc (0 : ℝ) R) :
          ContDiffAt ℝ 2 (fun y => f (y, η)) X := by
        apply (((hs.f_smooth.contDiffAt ((domain_isOpen Λ).mem_nhds (hD X hX))).comp X
          (contDiffAt_id.prodMk contDiffAt_const))).of_le
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
      unfold p1 partialY
      exact div_pos (mul_pos_of_neg_of_neg (by linarith) (show deriv (fun y => f (y, η)) R < 0 by
          apply (fun {f : ℝ → ℝ} {R L : ℝ}
            (hR : 0 < R) (hL : 0 < L)
            (hf : ∀ x ∈ Icc (0 : ℝ) R, ContDiffAt ℝ 2 f x)
            (hB : ∀ x ∈ Icc (0 : ℝ) R, 0 < f x)
            (hsource : ∀ x ∈ Ioo (0 : ℝ) R,
              0 < -2 * L * (x * deriv (deriv f) x + 2 * deriv f x) / f x) ↦ show deriv f R < 0 by
              have hE : ContinuousOn (fun x => x ^ 2 * deriv f x) (Icc (0 : ℝ) R) := by
                intro x hx
                exact (radial_flux_hasDerivAt (hf x hx)).continuousAt.continuousWithinAt
              have hF := (show StrictAntiOn (fun x => x ^ 2 * deriv f x) (Icc (0 : ℝ) R) by
                  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hE
                  intro x hx
                  rw [interior_Icc] at hx
                  rw [(radial_flux_hasDerivAt (hf x ⟨hx.1.le, hx.2.le⟩)).deriv]
                  have hC := hsource x hx
                  have hfx := hB x ⟨hx.1.le, hx.2.le⟩
                  have hI : 0 < -2 * L * (x * deriv (deriv f) x + 2 * deriv f x) :=
                    (div_pos_iff_of_pos_right hfx).1 hC
                  have hG : x * deriv (deriv f) x + 2 * deriv f x < 0 := by
                    nlinarith
                  exact mul_neg_of_pos_of_neg hx.1 hG) (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, hR.le⟩)
                (show R ∈ Icc 0 R from ⟨hR.le, le_rfl⟩) hR
              simp [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at hF
              by_contra hd
              have hm := mul_nonneg (sq_nonneg R) (le_of_not_gt hd)
              linarith) hR hL hH hB
          intro X hX
          have hXc : X ∈ Icc (0 : ℝ) R := ⟨hX.1.le, hX.2.le⟩
          have heq := Sq_eq_radial hs (hD X hXc) (hB X hXc).ne'
          have hC := hsource X hXc
          rw [heq] at hC
          simpa [radialDifferential, partialY, iteratedDeriv_succ,
            iteratedDeriv_zero, Nat.cast_ofNat] using hC)) (hB R ⟨hR.le, le_rfl⟩)) F.family.natural hΛ hX hp.1.2 hp.2 (NaturalAxisRange.L_pos hsmall hp.2)
  · intro X hX'
    exact F.family.positive (X, p.2) (entrance_mem_strip (hA X hX'))
      (hA X hX').1.1 (hA X hX').1.2
  · intro X hX'
    exact hsource (X, p.2) (hA X hX')

theorem CoefficientProfile.cone_at_four {h j σ Λ C δ} {P0}
    {d : AnalyticInputs h j σ P0} (F : CoefficientProfile d Λ C)
    (hsmall : NaturalAxisRange.Parameters h j) (hδ : 0 < δ) (hΛ : 1 ≤ Λ)
    (hscale : 1 + 2 * AxisEvaluation.jetBound d.coefficients.epsilon 5 1 0 *
      profileErrorConstant d / δ ≤ Λ)
    (hC : entranceNormalization d Λ δ ≤ C)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ δ →
      99 / 100 < NaturalAxisData.chi h j σ η)
    {η} (hη : η ∈ Icc (-1 : ℝ) 1)
    (hp1 : 0 < p1 F.family.f (4 / Λ, η)) :
    9 / 4 < coneSize F.family.f F.family.U (4 / Λ, η) := by
  have hΛpos : 0 < Λ := by linarith
  have hD : rescalePoint Λ (4 / Λ, η) = (4, η) := by
    unfold rescalePoint
    congr 1
    field_simp
  have hA : rescalePoint Λ (4 / Λ, η) ∈ entranceSet := by
    rw [hD]
    exact ⟨by norm_num, hη⟩
  by_cases hG : 99 / 100 ≤ NaturalAxisData.chi h j σ η
  · have hs := F.family.slope η (original_interval_interior hη) hG
    change 23 / 10 < p1 F.family.f (4 / Λ, η) at hs
    have hN := div_nonneg (sq_nonneg (p2 F.family.f F.family.U (4 / Λ, η))) hp1.le
    unfold coneSize
    linarith
  · have hZ : δ < |NaturalAxisData.Z h j P0 η| := by
          by_contra hn
          exact hG (hcut η hη (le_of_not_gt hn)).le
    have hf : 0 < F.family.f (4 / Λ, η) :=
      F.family.positive (4 / Λ, η) (entrance_mem_strip hA) hA.1.1 hA.1.2
    have hF : 100 * Λ * F.family.f (4 / Λ, η) ≤ δ := by simp_all [F.f_eq, angularField_small, F.norm_ball]
    have hb : (6 / 5 : ℝ) ^ 2 < (p2 F.family.f F.family.U (4 / Λ, η)) ^ 2 :=
      (fun {Λ δ f n : ℝ}
      (hΛ : 1 ≤ Λ) (hδ : 0 < δ) (hf : 0 < f)
      (hsmall : 100 * Λ * f ≤ δ) (hn : δ / 2 < |n|) ↦ show (6 / 5 : ℝ) ^ 2 < ((4 / Λ) * n / (Real.sqrt (2 * (4 / Λ)) * f)) ^ 2 by
          have hΛpos : 0 < Λ := by linarith
          have hX : 0 < 4 / Λ := by positivity
          have hI : Λ * (4 / Λ) = 4 := by field_simp
          have hM : 4 / Λ ≤ 4 := by
            apply (div_le_iff₀ hΛpos).2
            linarith
          have hJ : Real.sqrt (2 * (4 / Λ)) ≤ 3 := by grind [Real.sqrt_le_iff]
          have hE : 0 < Real.sqrt (2 * (4 / Λ)) * f := by positivity
          have hEb : Λ * (Real.sqrt (2 * (4 / Λ)) * f) ≤ 3 * δ / 100 := by
            have hm := mul_le_mul_of_nonneg_right hJ hf.le
            have hm' := mul_le_mul_of_nonneg_left hm hΛpos.le
            linarith
          have hn' : 2 * δ < Λ * ((4 / Λ) * |n|) := by
            rw [← mul_assoc, hI]
            linarith
          have hH : (6 / 5 : ℝ) * (Real.sqrt (2 * (4 / Λ)) * f) < (4 / Λ) * |n| := by
            apply (mul_lt_mul_iff_of_pos_left hΛpos).1
            linarith
          have hB : |(4 / Λ) * n / (Real.sqrt (2 * (4 / Λ)) * f)| =
              (4 / Λ) * |n| / (Real.sqrt (2 * (4 / Λ)) * f) := by
            rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos hE]
          have hr : (6 / 5 : ℝ) < |(4 / Λ) * n / (Real.sqrt (2 * (4 / Λ)) * f)| := by
            rw [hB]
            exact (lt_div_iff₀ hE).2 hH
          nlinarith only [sq_abs ((4 / Λ) * n / (Real.sqrt (2 * (4 / Λ)) * f)), hscale, hC, hp1, hD, hA, hF, hΛ, hf, hsmall, hn, hΛpos, hX, hI, hM, hJ, hE, hEb, hn', hH, hB, hr]) hΛ hδ hf hF (show δ / 2 < |ns F.family.U (4 / Λ, η)| by
              rw [F.U_eq]
              exact (fun {h j σ Λ K δ : ℝ} {P0 : ℝ → ℝ}
              (v : CoefficientFamily h j σ P0) (hsmall : NaturalAxisRange.Parameters h j)
              (hK : 0 ≤ K) (hδ : 0 < δ)
              (hscale : 1 + 2 * AxisEvaluation.jetBound v.epsilon 5 1 0 * K / δ ≤ Λ)
              x (hx : ‖x - referencePair v‖ ≤ K / (2 * Λ))
              {p : ℝ × ℝ} (hp : rescalePoint Λ p ∈ entranceSet)
              (hZ : δ < |NaturalAxisData.Z h j P0 p.2|) ↦ show δ / 2 < |ns (axialField j Λ x) p| by
                  have hb := AxisEvaluation.jetBound_nonneg v.epsilon_pos (by norm_num : (1 : ℝ) ≤ 5) 1 0
                  have hbK : 0 ≤ AxisEvaluation.jetBound v.epsilon 5 1 0 * K := mul_nonneg hb hK
                  have hΛ : 0 < Λ := by
                    have ht : 0 ≤ 2 * AxisEvaluation.jetBound v.epsilon 5 1 0 * K / δ := by positivity
                    linarith
                  have hΛ' : 2 * AxisEvaluation.jetBound v.epsilon 5 1 0 * K / δ < Λ := by linarith
                  have hL : 0 < NaturalAxisData.L h p.2 := NaturalAxisRange.L_pos hsmall hp.2
                  have he := ns_error v hΛ hK x hx hp hL.ne'
                  have he' : |ns (axialField j Λ x) p - NaturalAxisData.Z h j P0 p.2 / NaturalAxisData.L h p.2| <
                      δ / 2 := by
                    apply he.trans_lt
                    rw [div_lt_iff₀ hΛ]
                    have ht := (div_lt_iff₀ hδ).1 hΛ'
                    linarith
                  have hO : δ < |NaturalAxisData.Z h j P0 p.2 / NaturalAxisData.L h p.2| := by
                    rw [abs_div, abs_of_pos hL]
                    apply hZ.trans_le
                    apply (le_div_iff₀ hL).2
                    exact mul_le_of_le_one_right (abs_nonneg _) (L_le_one hsmall p.2)
                  have hB := abs_sub_abs_le_abs_sub
                    (NaturalAxisData.Z h j P0 p.2 / NaturalAxisData.L h p.2) (ns (axialField j Λ x) p)
                  rw [abs_sub_comm] at hB
                  linarith) d.coefficients hsmall (profileErrorConstant_nonneg d) hδ hscale
                F.coefficients F.norm_error hA hZ)
    have hc := (fun {a b : ℝ} (ha : 0 < a) (hb : (6 / 5 : ℝ) ^ 2 < b ^ 2) ↦ show 12 / 5 < a + b ^ 2 / a by
        calc
          12 / 5 < (a ^ 2 + b ^ 2) / a := by
            apply (lt_div_iff₀ ha).2
            linarith [sq_nonneg (a - 6 / 5)]
          _ = _ := by field_simp) hp1 hb
    change 9 / 4 < p1 F.family.f (4 / Λ, η) +
      p2 F.family.f F.family.U (4 / Λ, η) ^ 2 / p1 F.family.f (4 / Λ, η)
    linarith

/-- The actual natural profiles satisfy the entrance test, with a fixed
strict cone margin and their complete coefficient-space witness. -/
structure EntranceProfile {h j σ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (Λ C : ℝ) where
  profile : CoefficientProfile d Λ C
  source_lower : ∀ p, rescalePoint Λ p ∈ entranceSet →
    (19 / 20 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 5 / 2 <
      Sq h profile.family.f profile.family.U profile.family.Ubar p
  slope_positive : ∀ p, rescalePoint Λ p ∈ entranceSet → 0 < p.1 →
    0 < p1 profile.family.f p
  cone_margin : ∀ η ∈ Icc (-1 : ℝ) 1,
    9 / 4 < coneSize profile.family.f profile.family.U (4 / Λ, η)

/-- A single large scale works for every subsequent sufficiently large
normalization. Both choices are made from the constructed analytic inputs. -/
theorem exists_entranceProfile {h j σ δ} {P0}
    (d : AnalyticInputs h j σ P0) (hsmall : NaturalAxisRange.Parameters h j)
    (hσ : 0 < σ) (hP0 : ContDiff ℝ ∞ P0) (hδ : 0 < δ)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ δ →
      99 / 100 < NaturalAxisData.chi h j σ η) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ → ∀ C,
      entranceNormalization d Λ δ ≤ C → Nonempty (EntranceProfile d Λ C) := by
  obtain ⟨M₁, hM₁, hB⟩ := exists_coefficientProfile d hsmall hσ hP0
  obtain ⟨M₂, hM₂, hD⟩ := actual_source_lower d hsmall hσ (profileErrorConstant_nonneg d)
  let N := 1 + 2 * AxisEvaluation.jetBound d.coefficients.epsilon 5 1 0 *
    profileErrorConstant d / δ
  refine ⟨max 1 (max M₁ (max M₂ N)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ C hC
  have hΛone : 1 ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛone
  have hΛa := (le_max_right _ _).trans hΛ
  have hΛb := (le_max_right _ _).trans hΛa
  have hA : d.normalizationThreshold Λ ≤ C := (entranceNormalization_ge d hΛpos hδ).trans hC
  obtain ⟨F⟩ := hB Λ ((le_max_left _ _).trans hΛa : M₁ ≤ Λ) C hA
  have hs : ∀ p, rescalePoint Λ p ∈ entranceSet →
      (19 / 20 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 5 / 2 <
        Sq h F.family.f F.family.U F.family.Ubar p := by
    intro p hp
    rw [F.f_eq, F.U_eq, F.Ubar_eq]
    exact hD Λ ((le_max_left _ _).trans hΛb : M₂ ≤ Λ) C ((Real.exp_pos _).trans_le hA : 0 < C) F.coefficients F.norm_error p hp
  have hF : ∀ p, rescalePoint Λ p ∈ entranceSet →
      0 < Sq h F.family.f F.family.U F.family.Ubar p := by
    intro p hp
    have hc : 0 ≤ NaturalAxisData.chi h j σ p.2 := (NaturalAxisData.chi_bounds h j hσ p.2).1
    have hL : 0 < NaturalAxisData.L h p.2 := NaturalAxisRange.L_pos hsmall hp.2
    have hg : 0 ≤ (19 / 20 : ℝ) * NaturalAxisData.L h p.2 * Λ *
      NaturalAxisData.chi h j σ p.2 := by positivity
    linarith [hs p hp]
  have ha : ∀ p, rescalePoint Λ p ∈ entranceSet → 0 < p.1 →
      0 < p1 F.family.f p := fun p hp hX => F.p1_pos hsmall hΛpos hF hp hX
  refine ⟨{profile := F, source_lower := hs, slope_positive := ha, cone_margin := ?_}⟩
  intro η hη
  have hE : rescalePoint Λ (4 / Λ, η) ∈ entranceSet := by
    have heq : Λ * (4 / Λ) = 4 := by field_simp
    change (Λ * (4 / Λ), η) ∈ entranceSet
    rw [heq]
    exact ⟨by norm_num, hη⟩
  exact F.cone_at_four hsmall hδ hΛone ((le_max_right _ _).trans hΛb : N ≤ Λ) hC hcut hη
    (ha (4 / Λ, η) hE (by positivity))

theorem first_two_derivatives_continuous {g : ℝ → ℝ} {x}
    (hg : ContDiffAt ℝ 2 g x) :
    ContinuousAt (deriv g) x ∧ ContinuousAt (deriv (deriv g)) x := by
  have hA : ContDiffAt ℝ 1 (deriv g) x := (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hB : ContDiffAt ℝ 0 (deriv (deriv g)) x := (hA.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
  exact ⟨hA.continuousAt, hB.continuousAt⟩

theorem angular_flux_integral {g} L R
    (hg : ∀ x ∈ uIcc (0 : ℝ) R, ContDiffAt ℝ 2 g x) :
    (∫ x in (0 : ℝ)..R, -4 * L * x * (x * deriv (deriv g) x + 2 * deriv g x)) =
      -4 * L * R ^ 2 * deriv g R := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun t => -4 * L * (t ^ 2 * deriv g t))
        (-4 * L * x * (x * deriv (deriv g) x + 2 * deriv g x)) x := by
    intro x hx
    convert! (radial_flux_hasDerivAt (hg x hx)).const_mul (-4 * L) using 1
    ring
  have hc : ContinuousOn (fun x => -4 * L * x *
      (x * deriv (deriv g) x + 2 * deriv g x)) (uIcc (0 : ℝ) R) := by
    intro x hx
    have hj := first_two_derivatives_continuous (hg x hx)
    exact ((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_id.mul hj.2).add (continuousAt_const.mul hj.1))).continuousWithinAt
  simpa [zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, sub_zero, mul_assoc] using
    integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

theorem axial_flux_integral {g} L R
    (hg : ∀ x ∈ uIcc (0 : ℝ) R, ContDiffAt ℝ 2 g x) :
    (∫ x in (0 : ℝ)..R, -2 * L * (x * deriv (deriv g) x + deriv g x)) =
      -2 * L * R * deriv g R := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun t => -2 * L * (t * deriv g t))
        (-2 * L * (x * deriv (deriv g) x + deriv g x)) x := by
    intro x hx
    have hA : ContDiffAt ℝ 1 (deriv g) x := ((hg x hx).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    convert! ((hasDerivAt_id x).mul
      (hA.differentiableAt (by norm_num)).hasDerivAt).const_mul (-2 * L) using 1
    simp only [id_eq, one_mul]
    ring
  have hc : ContinuousOn (fun x => -2 * L *
      (x * deriv (deriv g) x + deriv g x)) (uIcc (0 : ℝ) R) := by
    intro x hx
    have hj := first_two_derivatives_continuous (hg x hx)
    exact (continuousAt_const.mul
      ((continuousAt_id.mul hj.2).add hj.1)).continuousWithinAt
  simpa only [zero_mul, mul_zero, sub_zero, mul_assoc] using
    integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

/-- The regular angular primitive of the actual source. This is the
manuscript's `Q_s`, before multiplication by `X/L`. -/
noncomputable def regularAngularLag (h : ℝ) (f U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..p.1, (2 * x * f (x, p.2)) * Sq h f U V (x, p.2)) /
    (p.1 * (2 * p.1 * f p))

theorem angular_source_integral {h j Λ} {P0 a}
    {f U V Pr} (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    (hΛ : 0 < Λ) {p} (hp : p ∈ domain Λ)
    (hf : ∀ x ∈ uIcc (0 : ℝ) p.1, f (x, p.2) ≠ 0) :
    (∫ x in (0 : ℝ)..p.1, (2 * x * f (x, p.2)) * Sq h f U V (x, p.2)) =
      -4 * NaturalAxisData.L h p.2 * p.1 ^ 2 * partialY f p := by
  have hA (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) p.1) : (x, p.2) ∈ domain Λ :=
    domain_segment hΛ hp hx
  have hB (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) p.1) :
      ContDiffAt ℝ 2 (fun t => f (t, p.2)) x := (((hs.f_smooth.contDiffAt ((domain_isOpen Λ).mem_nhds (hA x hx))).comp x
      (contDiffAt_id.prodMk contDiffAt_const))).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  calc
    _ = ∫ x in (0 : ℝ)..p.1, -4 * NaturalAxisData.L h p.2 * x *
        (x * deriv (deriv (fun t => f (t, p.2))) x +
          2 * deriv (fun t => f (t, p.2)) x) := by
      apply integral_congr
      intro x hx
      dsimp
      rw [Sq_eq_radial hs (hA x hx) (hf x hx)]
      simp [radialDifferential, partialY, iteratedDeriv_succ, iteratedDeriv_zero]
      field_simp [hf x hx] ; ring
    _ = _ := angular_flux_integral (NaturalAxisData.L h p.2) p.1 hB

theorem regularAngularLag_eq {h j Λ} {P0 a}
    {f U V Pr} (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    (hΛ : 0 < Λ) {p} (hp : p ∈ domain Λ) (hX : p.1 ≠ 0)
    (hf : ∀ x ∈ uIcc (0 : ℝ) p.1, f (x, p.2) ≠ 0) :
    regularAngularLag h f U V p = -2 * NaturalAxisData.L h p.2 * partialY f p / f p := by grind [Prod.eta, regularAngularLag, angular_source_integral hs hΛ hp hf, right_mem_uIcc, angular_source_integral]

/-- The positive first coordinate is the actual scaled regular lag, not
an independently supplied slope. -/
theorem p1_eq_scaled_regularAngularLag {h j Λ} {P0 a}
    {f U V Pr} (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    (hΛ : 0 < Λ) {p} (hp : p ∈ domain Λ) (hX : p.1 ≠ 0)
    (hL : NaturalAxisData.L h p.2 ≠ 0)
    (hf : ∀ x ∈ uIcc (0 : ℝ) p.1, f (x, p.2) ≠ 0) :
    p1 f p = p.1 * regularAngularLag h f U V p / NaturalAxisData.L h p.2 := by
  rw [regularAngularLag_eq hs hΛ hp hX hf]
  unfold p1
  apply (eq_div_iff hL).2
  ring

noncomputable def Sn (h : ℝ) (U V Pr : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -transportW h V p * (p.1 * partialY U p) -
    NaturalAxisData.A h * (1 - 2 * p.2 * U p) * U p -
    transportH h U p * partialEta U p - NaturalAxisData.d p.2 * partialEta Pr p +
    4 * NaturalAxisData.A h * p.2 * Pr p + 2 * p.2 * p.1 * partialY Pr p

noncomputable def regularAxialLag (h : ℝ) (U V Pr : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..p.1, Sn h U V Pr (x, p.2)) / p.1

theorem Sn_eq_radial {h j Λ} {P0 a} {f U V Pr}
    (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    {p} (hp : p ∈ domain Λ) :
    Sn h U V Pr p = -2 * NaturalAxisData.L h p.2 * radialDifferential 1 U p := by
  have he := hs.axial_equation p hp
  unfold Sn
  linear_combination he

theorem axial_source_integral {h j Λ} {P0 a}
    {f U V Pr} (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    (hΛ : 0 < Λ) {p} (hp : p ∈ domain Λ) :
    (∫ x in (0 : ℝ)..p.1, Sn h U V Pr (x, p.2)) =
      -2 * NaturalAxisData.L h p.2 * p.1 * partialY U p := by
  have hA (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) p.1) : (x, p.2) ∈ domain Λ :=
    domain_segment hΛ hp hx
  have hB (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) p.1) :
      ContDiffAt ℝ 2 (fun t => U (t, p.2)) x := (((hs.U_smooth.contDiffAt ((domain_isOpen Λ).mem_nhds (hA x hx))).comp x
      (contDiffAt_id.prodMk contDiffAt_const))).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  calc
    _ = ∫ x in (0 : ℝ)..p.1, -2 * NaturalAxisData.L h p.2 *
        (x * deriv (deriv (fun t => U (t, p.2))) x +
          deriv (fun t => U (t, p.2)) x) := by
      apply integral_congr
      intro x hx
      dsimp
      rw [Sn_eq_radial hs (hA x hx)]
      simp [radialDifferential, partialY, iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_one, one_mul]
    _ = _ := axial_flux_integral (NaturalAxisData.L h p.2) p.1 hB

theorem regularAxialLag_eq {h j Λ} {P0 a}
    {f U V Pr} (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    (hΛ : 0 < Λ) {p} (hp : p ∈ domain Λ) (hX : p.1 ≠ 0) :
    regularAxialLag h U V Pr p = -2 * NaturalAxisData.L h p.2 * partialY U p := by
  rw [regularAxialLag, axial_source_integral hs hΛ hp]
  field_simp

theorem ns_eq_scaled_regularAxialLag {h j Λ} {P0 a}
    {f U V Pr} (hs : IsNaturalSolution h j Λ P0 a f U V Pr)
    (hΛ : 0 < Λ) {p} (hp : p ∈ domain Λ) (hX : p.1 ≠ 0)
    (hL : NaturalAxisData.L h p.2 ≠ 0) :
    ns U p = regularAxialLag h U V Pr p / NaturalAxisData.L h p.2 := by
  rw [regularAxialLag_eq hs hΛ hp hX]
  unfold ns
  field_simp

end NavierStokes.NaturalEntrance

end
