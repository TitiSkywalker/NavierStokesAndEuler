module

public import NavierStokes.R3.LpNormTools
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.CancelDenoms.Core
public import NavierStokes.R3.ComparisonSetup

@[expose] public section

/-!
# Finite-energy bounds for whole-space comparison

The hypotheses in this module concern only square integrability and
measurability. In particular, the comparison field need not have compact
support or any globally bounded derivative.
-/


noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace NavierStokesR3.Comparison
open scoped ContDiff ENNReal

open ProblemStatement

/-- The explicit square-integrability condition is the usual `MemLp` condition
once measurability of the velocity slice is known. -/
theorem squareIntegrableAtTime_iff_memLp {u} {t}
    (hu : AEStronglyMeasurable (fun x : Space => u (t, x)) volume) :
    SquareIntegrableAtTime u t ↔ MemLp (fun x : Space => u (t, x)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm hu).symm

/-- Joint continuity on a time slab gives continuity of every spatial slice,
including a boundary time. -/
theorem continuous_slice_of_continuousOn {times} {u : VelocityField}
    (hu : ContinuousOn u (times ×ˢ univ)) {t} (ht : t ∈ times) :
    Continuous (fun x : Space => u (t, x)) := continuous_iff_continuousAt.2 (fun x => ((hu.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ x⟩) : ContinuousOn (fun x : Space => u (t, x)) univ) x (mem_univ x)).continuousAt
    Filter.univ_mem)

/-- The elementary pointwise estimate used for the difference energy. -/
theorem norm_sub_sq_le_twice {E} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := mul_self_le_mul_self (norm_nonneg (a - b)) (norm_sub_le a b)
  linarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Uniform finite energy is stable under taking the velocity difference. -/
theorem uniformFiniteEnergy_sub {times} {u v}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : Space => u (t, x)) volume)
    (hv_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : Space => v (t, x)) volume)
    (hu : UniformFiniteEnergy times u) (hv : UniformFiniteEnergy times v) :
    UniformFiniteEnergy times (fun z => u z - v z) := by
  obtain ⟨Eu, hEu, hu⟩ := hu
  obtain ⟨Ev, hEv, hv⟩ := hv
  refine ⟨2 * (Eu + Ev), by positivity, ?_⟩
  intro t ht
  obtain ⟨hE, hA⟩ := hu t ht
  obtain ⟨hF, hB⟩ := hv t ht
  refine ⟨(fun {u v : VelocityField} {t : ℝ}
      (hu_meas : AEStronglyMeasurable (fun x : Space => u (t, x)) volume)
      (hv_meas : AEStronglyMeasurable (fun x : Space => v (t, x)) volume)
      (hu : SquareIntegrableAtTime u t) (hv : SquareIntegrableAtTime v t) ↦ show SquareIntegrableAtTime (fun z => u z - v z) t by
      exact (squareIntegrableAtTime_iff_memLp (hu_meas.sub hv_meas)).2
        (((squareIntegrableAtTime_iff_memLp hu_meas).1 hu).sub
          ((squareIntegrableAtTime_iff_memLp hv_meas).1 hv))) (hu_meas t ht) (hv_meas t ht) hE hF, ?_⟩
  have hG := (fun {E : Type} [NormedAddCommGroup E] {f g : Space → E}
      (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) ↦ show l2Sq (fun x => f x - g x) ≤ 2 * (l2Sq f + l2Sq g) by
      have hC := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
      have hD := (memLp_two_iff_integrable_sq_norm hg.1).1 hg
      calc
        l2Sq (fun x => f x - g x) ≤
            ∫ x, 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) :=
          integral_mono ((memLp_two_iff_integrable_sq_norm (hf.sub hg).1).1 (hf.sub hg)) ((hC.add hD).const_mul 2)
            (fun x => norm_sub_sq_le_twice (f x) (g x))
        _ = 2 * (l2Sq f + l2Sq g) := by
          rw [integral_const_mul, integral_add hC hD]
          rfl)
    ((squareIntegrableAtTime_iff_memLp (hu_meas t ht)).1 hE)
    ((squareIntegrableAtTime_iff_memLp (hv_meas t ht)).1 hF)
  dsimp [kineticEnergy, l2Sq] at hA hB hG ⊢
  linarith

/-- The preceding result applies to fields jointly continuous on the slab. -/
theorem uniformFiniteEnergy_sub_of_continuousOn {times} {u v : VelocityField}
    (hu_cont : ContinuousOn u (times ×ˢ univ))
    (hv_cont : ContinuousOn v (times ×ˢ univ))
    (hu : UniformFiniteEnergy times u) (hv : UniformFiniteEnergy times v) :
    UniformFiniteEnergy times (fun z => u z - v z) :=
  uniformFiniteEnergy_sub
    (fun _ ht => (continuous_slice_of_continuousOn hu_cont ht).aestronglyMeasurable)
    (fun _ ht => (continuous_slice_of_continuousOn hv_cont ht).aestronglyMeasurable) hu hv

/-- A kinetic-energy bound is also a bound for the squared `L²` norm. -/
theorem uniformFiniteEnergy_l2Sq_bound {times} {u}
    (hu : UniformFiniteEnergy times u) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ times,
      SquareIntegrableAtTime u t ∧ l2Sq (fun x => u (t, x)) ≤ M := by
  obtain ⟨E, hE, hu⟩ := hu
  refine ⟨2 * E, by positivity, ?_⟩
  intro t ht
  obtain ⟨hB, hA⟩ := hu t ht
  refine ⟨hB, ?_⟩
  dsimp [kineticEnergy, l2Sq] at hA ⊢
  linarith

/-- Every component product is dominated by the Euclidean squared norm. -/
theorem norm_component_mul_le_sq (a : Space) i j :
    ‖a i * a j‖ ≤ ‖a‖ ^ 2 := by grind [norm_mul, pow_two, mul_le_mul, PiLp.norm_apply_le, norm_nonneg]

/-- Pointwise domination of the nonlinear tensor by the two energy densities. -/
theorem tensorDiff_norm_le u v t i j x :
    ‖tensorDiff u v t i j x‖ ≤ ‖u (t, x)‖ ^ 2 + ‖v (t, x)‖ ^ 2 := (norm_sub_le _ _).trans
    (add_le_add (norm_component_mul_le_sq (u (t, x)) i j)
      (norm_component_mul_le_sq (v (t, x)) i j))

/-- Every component of the tensor difference lies in `L¹`. -/
theorem tensorDiff_integrable {u v} {t}
    (hu : MemLp (fun x : Space => u (t, x)) 2 volume)
    (hv : MemLp (fun x : Space => v (t, x)) 2 volume) i j :
    Integrable (tensorDiff u v t i j) volume := (((memLp_two_iff_integrable_sq_norm hu.1).1 hu).add ((memLp_two_iff_integrable_sq_norm hv.1).1 hv)).mono' ((fun {u v : VelocityField} {t : ℝ}
   (hu : AEStronglyMeasurable (fun x : Space => u (t, x)) volume)
   (hv : AEStronglyMeasurable (fun x : Space => v (t, x)) volume) ↦ show AEStronglyMeasurable (tensorDiff u v t i j) volume by
      exact (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hu).mul ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hu)).sub (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hv).mul ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hv))) hu.1 hv.1)
    (ae_of_all _ (tensorDiff_norm_le u v t i j))

/-- A single `L¹` bound works for all times and all tensor components. -/
theorem uniformFiniteEnergy_tensorDiff_bound {times} {u v}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : Space => u (t, x)) volume)
    (hv_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : Space => v (t, x)) volume)
    (hu : UniformFiniteEnergy times u) (hv : UniformFiniteEnergy times v) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ times, ∀ i j,
      Integrable (tensorDiff u v t i j) volume ∧
        (∫ x, ‖tensorDiff u v t i j x‖) ≤ M := by
  obtain ⟨Mu, hMu, hu⟩ := uniformFiniteEnergy_l2Sq_bound hu
  obtain ⟨Mv, hMv, hv⟩ := uniformFiniteEnergy_l2Sq_bound hv
  refine ⟨Mu + Mv, add_nonneg hMu hMv, ?_⟩
  intro t ht i j
  obtain ⟨hA, hC⟩ := hu t ht
  obtain ⟨hB, hD⟩ := hv t ht
  have hE := (squareIntegrableAtTime_iff_memLp (hu_meas t ht)).1 hA
  have hF := (squareIntegrableAtTime_iff_memLp (hv_meas t ht)).1 hB
  exact ⟨tensorDiff_integrable hE hF i j,
    ((fun {u v : VelocityField} {t : ℝ}
      (hu : MemLp (fun x : Space => u (t, x)) 2 volume)
      (hv : MemLp (fun x : Space => v (t, x)) 2 volume) (i j : Fin 3) ↦ show (∫ x, ‖tensorDiff u v t i j x‖) ≤
        l2Sq (fun x => u (t, x)) + l2Sq (fun x => v (t, x)) by
        have hA := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
        have hB := (memLp_two_iff_integrable_sq_norm hv.1).1 hv
        calc
          (∫ x, ‖tensorDiff u v t i j x‖) ≤
              ∫ x, ‖u (t, x)‖ ^ 2 + ‖v (t, x)‖ ^ 2 :=
            integral_mono (tensorDiff_integrable hu hv i j).norm (hA.add hB)
              (tensorDiff_norm_le u v t i j)
          _ = _ := integral_add hA hB) hE hF i j).trans (add_le_add hC hD)⟩

/-- The finite energy hypothesis gives a uniform bound for the ordinary `L²`
norm, with membership in `L²` recorded explicitly. -/
theorem uniformFiniteEnergy_lpNorm_two_bound {times} {u}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : Space => u (t, x)) volume)
    (hu : UniformFiniteEnergy times u) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ times,
      MemLp (fun x : Space => u (t, x)) 2 volume ∧
        comparisonLpNorm 2 (fun x => u (t, x)) ≤ M := by
  obtain ⟨M, _, hM⟩ := uniformFiniteEnergy_l2Sq_bound hu
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, ?_⟩
  intro t ht
  obtain ⟨hB, hA⟩ := hM t ht
  have hLp := (squareIntegrableAtTime_iff_memLp (hu_meas t ht)).1 hB
  refine ⟨hLp, ?_⟩
  rw [LpNormTools.lpNorm_two_eq_sqrt_l2Sq hLp]
  exact Real.sqrt_le_sqrt hA

/-- The uniform tensor estimate in the common `comparisonLpNorm` notation. -/
theorem uniformFiniteEnergy_tensorDiff_lpNorm_one_bound {times}
    {u v}
    (hu_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : Space => u (t, x)) volume)
    (hv_meas : ∀ t ∈ times,
      AEStronglyMeasurable (fun x : Space => v (t, x)) volume)
    (hu : UniformFiniteEnergy times u) (hv : UniformFiniteEnergy times v) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ times, ∀ i j,
      Integrable (tensorDiff u v t i j) volume ∧ comparisonLpNorm 1 (tensorDiff u v t i j) ≤ M := by
  obtain ⟨M, hM, hA⟩ := uniformFiniteEnergy_tensorDiff_bound hu_meas hv_meas hu hv
  refine ⟨M, hM, ?_⟩
  intro t ht i j
  obtain ⟨hB, hle⟩ := hA t ht i j
  refine ⟨hB, ?_⟩
  rwa [LpNormTools.lpNorm_one_eq_integral_norm hB]

end NavierStokesR3.Comparison
