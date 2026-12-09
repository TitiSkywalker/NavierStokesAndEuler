module

public import NavierStokes.R3.ComparisonFiniteEnergy
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Prod
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
open EuclideanSpace

@[expose] public section

/-!
# Time averages of finite-energy fields

These averages use the ordinary Bochner integral on a finite closed time
interval. Their spatial integrability follows from joint continuity and the
uniform spatial integral bounds; no time derivative or global spatial
derivative bound is used.
-/


noncomputable section

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokesR3.Comparison
open scoped ENNReal InnerProductSpace

open ProblemStatement

/-- The time average against a scalar weight on the comparison interval. -/
def timeAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (a : ℝ → ℝ) (f : SpaceTime → E) (x : Space) : E :=
  ∫ t in Icc 0 T, a t • f (t, x)

/-- Joint continuity supplies measurability for the product of restricted
time measure and ordinary spatial volume. -/
theorem aestronglyMeasurable_slab {E} [NormedAddCommGroup E]
    {T} {f : SpaceTime → E} (hf : ContinuousOn f (slab 0 T)) :
    AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Space)) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

/-- An integrable bound on the spatial norm integrals proves integrability on
the whole slab. -/
theorem integrable_slab_of_integral_norm_le {E} [NormedAddCommGroup E]
    {T} {f : SpaceTime → E} {B}
    (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : Space => f (t, x)))
    (hB : IntegrableOn B (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖f (t, x)‖) ≤ B t) :
    Integrable f
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Space)) := by
  have hA := aestronglyMeasurable_slab hf
  apply (integrable_prod_iff hA).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hslice t ht
  · apply hB.mono' hA.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (f (t, x))))]
      using hbound t ht

/-- Weighting by a continuous scalar preserves slab continuity. -/
theorem continuousOn_time_weight {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T} {a : ℝ → ℝ} {f : SpaceTime → E}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T)) :
    ContinuousOn (fun z => a z.1 • f z) (slab 0 T) :=
  (ha.comp continuous_fst.continuousOn (fun _ hz => hz.1)).smul hf

/-- A field with a uniform spatial `L¹` bound has an integrable weighted
integrand on the time-space slab. -/
theorem timeAverage_integrand_integrable {E} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T M} {a : ℝ → ℝ} {f : SpaceTime → E}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : Space => f (t, x)))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖f (t, x)‖) ≤ M) :
    Integrable (fun z => a z.1 • f z)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Space)) := by
  apply integrable_slab_of_integral_norm_le (continuousOn_time_weight ha hf)
    (fun t ht => (hslice t ht).smul (a t))
    (ha.norm.integrableOn_Icc.mul_const M)
  intro t ht
  simp only [norm_smul]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg _)

/-- Fubini for a uniformly `L¹` field and a continuous time weight. -/
theorem integral_timeAverage_eq {E} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T M} {a} {f : SpaceTime → E}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : Space => f (t, x)))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖f (t, x)‖) ≤ M) :
    (∫ x, timeAverage T a f x) =
      ∫ t in Icc 0 T, a t • (∫ x : Space, f (t, x)) := by
  change (∫ x, ∫ t in Icc 0 T, a t • f (t, x)) = _
  rw [← integral_integral_swap (timeAverage_integrand_integrable ha hf hslice hbound)]
  simp [integral_smul]

/-- Cauchy--Schwarz for a Bochner integral over a finite measure space. -/
theorem norm_integral_sq_le_measure_mul_integral_sq
    {α E} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    ‖∫ x, f x ∂μ‖ ^ 2 ≤
        (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ)) ^ 2 := (show ‖∫ x, f x ∂μ‖ ^ 2 ≤
      (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ)) ^ 2 by simpa only [pow_two] using (mul_self_le_mul_self (norm_nonneg (∫ x, f x ∂μ)) ((norm_integral_le_integral_norm f).trans (show (∫ x, ‖f x‖ ∂μ) ≤
          Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ) by
          simpa only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
            ← Real.sqrt_eq_rpow] using (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
                (f := fun x => ‖f x‖) (g := fun _ => (1 : ℝ))
                (Filter.Eventually.of_forall (fun x => norm_nonneg (f x)))
                (Filter.Eventually.of_forall (fun _ => zero_le_one))
                (by simpa using hf.norm)
                (by simpa using (memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (1 : ℝ))))))))
    _ = μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg (sq_nonneg ‖f ·‖)),
        Real.sq_sqrt (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)]
      ring

/-- Squared norm integrability of the weighted joint field follows from a
uniform spatial square-integral bound. -/
theorem timeAverage_integrand_integrable_sq_norm {E} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T M} {a : ℝ → ℝ} {f : SpaceTime → E}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : Space => ‖f (t, x)‖ ^ 2))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖f (t, x)‖ ^ 2) ≤ M) :
    Integrable (fun z => ‖a z.1 • f z‖ ^ 2)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Space)) := by
  apply integrable_slab_of_integral_norm_le (continuousOn_time_weight ha hf |>.norm.pow 2)
    (show ∀ t ∈ Icc 0 T,
      Integrable (fun x => ‖a t • f (t, x)‖ ^ 2) by
        intro t ht
        simpa only [norm_smul, mul_pow] using (hslice t ht).const_mul (‖a t‖ ^ 2)) ((ha.norm.pow 2).integrableOn_Icc.mul_const M)
  intro t ht
  simp only [Pi.pow_apply, norm_pow, norm_norm, norm_smul, mul_pow, norm_mul]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hbound t ht) (sq_nonneg _)

/-- A uniform finite-energy bound also bounds every scalar coordinate's
ordinary spatial square integral. -/
theorem uniformFiniteEnergy_component_l2Sq_bound {T} {u : VelocityField}
    (hu_cont : ContinuousOn u (slab 0 T)) (hu : UniformFiniteEnergy (Icc 0 T) u)
    k :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T,
      Integrable (fun x : Space => ‖u (t, x) k‖ ^ 2) ∧
        (∫ x : Space, ‖u (t, x) k‖ ^ 2) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := uniformFiniteEnergy_l2Sq_bound hu
  refine ⟨M, hM0, ?_⟩
  intro t ht
  have hC : AEStronglyMeasurable (fun x => u (t, x)) volume :=
    (continuous_slice_of_continuousOn hu_cont ht).aestronglyMeasurable
  have hB := ((squareIntegrableAtTime_iff_memLp hC).1 (hM t ht).1).of_le ((proj k : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hC)
    (Filter.Eventually.of_forall (fun x => PiLp.norm_apply_le (u (t, x)) k))
  have hA := (memLp_two_iff_integrable_sq_norm hB.1).1 hB
  refine ⟨hA, ?_⟩
  apply le_trans (integral_mono hA (hM t ht).1 ?_) (hM t ht).2
  intro x
  simpa [pow_two, coe_proj] using
    mul_self_le_mul_self (norm_nonneg (u (t, x) k)) (PiLp.norm_apply_le (u (t, x)) k)

/-- Coordinate square-integral bounds for the difference field. -/
theorem uniformFiniteEnergy_difference_component_l2Sq_bound {T}
    {u v : VelocityField}
    (hu_cont : ContinuousOn u (slab 0 T)) (hv_cont : ContinuousOn v (slab 0 T))
    (hu : UniformFiniteEnergy (Icc 0 T) u) (hv : UniformFiniteEnergy (Icc 0 T) v)
    k :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T,
      Integrable (fun x : Space => ‖(u (t, x) - v (t, x)) k‖ ^ 2) ∧
        (∫ x : Space, ‖(u (t, x) - v (t, x)) k‖ ^ 2) ≤ M :=
  uniformFiniteEnergy_component_l2Sq_bound (hu_cont.sub hv_cont)
    (uniformFiniteEnergy_sub_of_continuousOn hu_cont hv_cont hu hv) k

/-- A scalar coordinate of the averaged difference is in `L²`, including
when the continuous weight is a derivative of a time test function. -/
theorem timeAverage_difference_component_memLp_two {T} {a}
    {u v : VelocityField} (ha : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (slab 0 T)) (hv_cont : ContinuousOn v (slab 0 T))
    (hu : UniformFiniteEnergy (Icc 0 T) u) (hv : UniformFiniteEnergy (Icc 0 T) v)
    k :
    MemLp (timeAverage T a (fun z => (u z - v z) k)) 2 volume := by
  obtain ⟨M, _, hM⟩ :=
    uniformFiniteEnergy_difference_component_l2Sq_bound hu_cont hv_cont hu hv k
  exact (fun {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E] {T M : ℝ} {a : ℝ → ℝ} {f : SpaceTime → E}
      ha hf
      hslice
      (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖f (t, x)‖ ^ 2) ≤ M) ↦ (((fun {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {f : SpaceTime → E}
      (hf : AEStronglyMeasurable f
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Space)))
      (hsq : Integrable (fun z : SpaceTime => ‖f z‖ ^ 2)
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Space))) ↦ show MemLp (fun x => ∫ t in Icc 0 T, f (t, x)) 2 volume by
          have havg := hf.prod_swap.integral_prod_right'
          apply (memLp_two_iff_integrable_sq_norm havg).2
          apply (hsq.integral_prod_right.const_mul
            (((volume : Measure ℝ).restrict (Icc 0 T)).real univ)).mono' (havg.norm.pow 2)
          filter_upwards [hsq.prod_left_ae, hf.prod_swap.prodMk_left] with x hxint hxmeas
          simpa [Pi.pow_apply, norm_pow, norm_norm, Prod.swap_prod_mk] using
            norm_integral_sq_le_measure_mul_integral_sq ((memLp_two_iff_integrable_sq_norm hxmeas).2 hxint)) (aestronglyMeasurable_slab (continuousOn_time_weight ha hf))
      (timeAverage_integrand_integrable_sq_norm ha hf hslice hbound)) : MemLp (timeAverage T a f) 2 volume)) ha
    ((proj k : Space →L[ℝ] ℝ).continuous.comp_continuousOn (hu_cont.sub hv_cont))
    (fun t ht => (hM t ht).1) (fun t ht => (hM t ht).2)

/-- Each nonlinear tensor component is jointly continuous on the slab. -/
theorem continuousOn_tensorDiff_field {T} {u v : VelocityField}
    (hu : ContinuousOn u (slab 0 T)) (hv : ContinuousOn v (slab 0 T))
    i j :
    ContinuousOn (fun z => tensorDiff u v z.1 i j z.2) (slab 0 T) := by
  simpa only [tensorDiff, Prod.mk.eta, Pi.sub_apply, Pi.mul_apply, Function.comp_def, coe_proj] using! (((proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn hu).mul ((proj j : Space →L[ℝ] ℝ).continuous.comp_continuousOn hu)).sub (((proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn hv).mul ((proj j : Space →L[ℝ] ℝ).continuous.comp_continuousOn hv))

/-- Uniform finite kinetic energy gives spatial `L¹` for each averaged
nonlinear tensor component. -/
theorem timeAverage_tensorDiff_integrable {T} {a}
    {u v : VelocityField} (ha : ContinuousOn a (Icc 0 T))
    (hu_cont : ContinuousOn u (slab 0 T)) (hv_cont : ContinuousOn v (slab 0 T))
    (hu : UniformFiniteEnergy (Icc 0 T) u) (hv : UniformFiniteEnergy (Icc 0 T) v)
    i j :
    Integrable (timeAverage T a (fun z => tensorDiff u v z.1 i j z.2)) := by
  obtain ⟨M, _, hM⟩ := uniformFiniteEnergy_tensorDiff_bound
    (fun t ht => (continuous_slice_of_continuousOn hu_cont ht).aestronglyMeasurable)
    (fun t ht => (continuous_slice_of_continuousOn hv_cont ht).aestronglyMeasurable) hu hv
  have timeAverage_integrable {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E] {T M : ℝ} {a : ℝ → ℝ} {f : SpaceTime → E}
      (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
      (hB : ∀ t ∈ Icc 0 T, Integrable (fun x => f (t, x)))
      (hA : ∀ t ∈ Icc 0 T, (∫ x, ‖f (t, x)‖) ≤ M) :
      Integrable (timeAverage T a f) := (timeAverage_integrand_integrable ha hf hB hA).integral_prod_right
  exact timeAverage_integrable ha (continuousOn_tensorDiff_field hu_cont hv_cont i j)
    (fun t ht => (hM t ht i j).1) (fun t ht => (hM t ht i j).2)

/-- Fubini for a complex spatial test once the tested field has a uniform
spatial `L¹` bound. -/
theorem timeAverage_complex_pairing_of_integrable {T M} {a}
    {f : SpaceTime → ℝ} {ψ}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hψ : Continuous ψ)
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : Space => (f (t, x) : ℂ) * ψ x))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖(f (t, x) : ℂ) * ψ x‖) ≤ M) :
    (∫ x, ((timeAverage T a f x : ℝ) : ℂ) * ψ x) =
      ∫ t in Icc 0 T, (a t : ℂ) * (∫ x : Space, (f (t, x) : ℂ) * ψ x) := by
  have hA : ContinuousOn (fun z => (f z : ℂ) * ψ z.2) (slab 0 T) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul
      (hψ.comp continuous_snd).continuousOn
  simpa [(fun T a f
      (ψ : Space → ℂ) x ↦ show timeAverage T a (fun z => (f z : ℂ) * ψ z.2) x =
        ((timeAverage T a f x : ℝ) : ℂ) * ψ x by
      change (∫ t in Icc 0 T, a t • ((f (t, x) : ℂ) * ψ x)) = _
      calc
        (∫ t in Icc 0 T, a t • ((f (t, x) : ℂ) * ψ x)) =
            ∫ t in Icc 0 T, ((a t * f (t, x) : ℝ) : ℂ) * ψ x := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun t => by
            simp [Complex.real_smul, Complex.ofReal_mul, mul_assoc])
        _ = (∫ t in Icc 0 T, ((a t * f (t, x) : ℝ) : ℂ)) * ψ x := integral_mul_const _ _
        _ = ((timeAverage T a f x : ℝ) : ℂ) * ψ x := by rw [integral_complex_ofReal]; rfl), Complex.real_smul] using
    integral_timeAverage_eq ha hA hslice hbound

/-- Uniformly `L¹` real fields may be tested against every bounded continuous
complex function before interchanging the time and spatial integrals. -/
theorem timeAverage_complex_pairing_of_bounded {T M} {a}
    {f} {ψ}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : Space => f (t, x)))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖f (t, x)‖) ≤ M)
    (hψ : Continuous ψ) (hψbound : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x, ((timeAverage T a f x : ℝ) : ℂ) * ψ x) =
      ∫ t in Icc 0 T, (a t : ℂ) * (∫ x : Space, (f (t, x) : ℂ) * ψ x) := by
  obtain ⟨C, hC⟩ := hψbound
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x => (f (t, x) : ℂ) * ψ x) := by
    simpa only [mul_comm] using!
      (hslice t ht).ofReal.bdd_mul hψ.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  apply timeAverage_complex_pairing_of_integrable ha hf hψ hA
    (M := C * M)
  intro t ht
  calc
    (∫ x, ‖(f (t, x) : ℂ) * ψ x‖) ≤
        ∫ x, C * ‖f (t, x)‖ := by
      apply integral_mono (hA t ht).norm ((hslice t ht).norm.const_mul C)
      intro x
      change ‖(f (t, x) : ℂ) * ψ x‖ ≤ C * ‖f (t, x)‖
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = C * ∫ x, ‖f (t, x)‖ := integral_const_mul _ _
    _ ≤ C * M := mul_le_mul_of_nonneg_left (hbound t ht) ((norm_nonneg (ψ 0)).trans (hC 0) : 0 ≤ C)

/-- Spatial `L²` control makes a scalar field times a complex `L²` test
integrable, with a coarse bound sufficient for Fubini. -/
theorem l2_complex_mul_integrable_and_norm_integral_le {f : Space → ℝ} {ψ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    Integrable (fun x => (f x : ℂ) * ψ x) ∧
      (∫ x, ‖(f x : ℂ) * ψ x‖) ≤ l2Sq f + l2Sq ψ := by
  have hA := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  have hψ_sq := (memLp_two_iff_integrable_sq_norm hψ.1).1 hψ
  have hB (x : Space) : ‖(f x : ℂ) * ψ x‖ ≤ ‖f x‖ ^ 2 + ‖ψ x‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real]
    linarith [sq_nonneg (‖f x‖ - ‖ψ x‖), mul_nonneg (norm_nonneg (f x)) (norm_nonneg (ψ x))]
  have hC := (hA.add hψ_sq).mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1).mul hψ.1) (Filter.Eventually.of_forall hB)
  refine ⟨hC, ?_⟩
  calc
    (∫ x, ‖(f x : ℂ) * ψ x‖) ≤ ∫ x, ‖f x‖ ^ 2 + ‖ψ x‖ ^ 2 :=
      integral_mono hC.norm (hA.add hψ_sq) hB
    _ = l2Sq f + l2Sq ψ := integral_add hA hψ_sq

/-- A uniformly square-integrable real field can be paired with a continuous
complex `L²` spatial test before interchanging time and space. -/
theorem timeAverage_complex_pairing_of_memLp_two {T M} {a}
    {f} {ψ}
    (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (slab 0 T))
    (hslice : ∀ t ∈ Icc 0 T, Integrable (fun x : Space => ‖f (t, x)‖ ^ 2))
    (hbound : ∀ t ∈ Icc 0 T, (∫ x : Space, ‖f (t, x)‖ ^ 2) ≤ M)
    (hψcont : Continuous ψ) (hψ : MemLp ψ 2 volume) :
    (∫ x, ((timeAverage T a f x : ℝ) : ℂ) * ψ x) =
      ∫ t in Icc 0 T, (a t : ℂ) * (∫ x : Space, (f (t, x) : ℂ) * ψ x) := by
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) :=
    l2_complex_mul_integrable_and_norm_integral_le ((fun t ht ↦ show MemLp (fun x => f (t, x)) 2 volume by
        have hfc : ContinuousOn (fun x => f (t, x)) univ :=
          hf.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun x _ => ⟨ht, mem_univ x⟩)
        exact (memLp_two_iff_integrable_sq_norm (show AEStronglyMeasurable (fun x => f (t, x)) volume by simpa [Measure.restrict_univ] using hfc.aestronglyMeasurable MeasurableSet.univ)).2 (hslice t ht)) t ht) hψ
  apply timeAverage_complex_pairing_of_integrable ha hf hψcont (fun t ht => (hA t ht).1)
    (M := M + l2Sq ψ)
  intro t ht
  exact (hA t ht).2.trans (add_le_add_left (hbound t ht) (l2Sq ψ))

end NavierStokesR3.Comparison
