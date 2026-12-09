module

public import NavierStokes.R3.CompactTimeIntegral
public import NavierStokes.R3.ComparisonCutoffs
public import NavierStokes.R3.ComparisonFiniteEnergy
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Constants supplied by the compactly supported comparison solution

These bounds are consequences of joint smoothness and one fixed compact
spatial support. They impose no condition on the competing solution.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NavierStokesR3.CompactComparisonBounds
open scoped ContDiff ENNReal Topology

open ProblemStatement Comparison
open NavierStokes.ProblemStatement (spatialDerivative)

/-- The shared compact support contains the support of every spatial slice. -/
theorem hasCompactSupport_slice {T} {u : VelocityField} {K}
    (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space => u (t, x)) ⊆ K)
    {t} (ht : t ∈ Icc (0 : ℝ) T) :
    HasCompactSupport (fun x : Space => u (t, x)) :=
  hK.of_isClosed_subset isClosed_closure (hsupp t ht)

/-- The candidate's first spatial derivative is bounded on all of space and
uniformly over the closed comparison interval. -/
theorem exists_gradient_bound {T} (hT : 0 < T) {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) {K} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space => u (t, x)) ⊆ K) :
    ∃ G, 0 ≤ G ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
      ‖spatialDerivative u t x‖ ≤ G := by
  obtain ⟨G, hG, hA⟩ := NavierStokes.PeriodicUniqueness.exists_gradient_bound hT hu hK
  refine ⟨G, hG.le, ?_⟩
  intro t ht x
  by_cases hx : x ∈ K
  · exact hA t ht x hx
  · have hB : spatialDerivative u t x = 0 :=
      fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hsupp t ht h))
    rw [hB, norm_zero]
    exact hG.le

/-- The ordinary cube-norm integral varies continuously with time. -/
theorem continuousOn_integral_norm_cube {T} {u : VelocityField}
    (hu : ContinuousOn u (slab 0 T)) {K} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space => u (t, x)) ⊆ K) :
    ContinuousOn (fun t => ∫ x : Space, ‖u (t, x)‖ ^ 3) (Icc (0 : ℝ) T) := by
  apply CompactTimeIntegral.continuousOn_integral
    (F := fun z => ‖u z‖ ^ 3) hK (hu.norm.pow 3)
  intro t ht x hx
  simp [(image_eq_zero_of_notMem_tsupport (f := fun y => u (t, y))
      (fun h => hx (hsupp t ht h)) : u (t, x) = 0), norm_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]

/-- One finite `L³` bound works at every time in the comparison interval. -/
theorem exists_lpNorm_three_bound {T} {u : VelocityField}
    (hu : ContinuousOn u (slab 0 T)) {K} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space => u (t, x)) ⊆ K) :
    ∃ U, 0 ≤ U ∧ ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (fun x : Space => u (t, x)) 3 volume ∧
        comparisonLpNorm 3 (fun x => u (t, x)) ≤ U := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_integral_norm_cube hu hK hsupp)
  refine ⟨(max C 0) ^ (3 : ℝ)⁻¹, by positivity, ?_⟩
  intro t ht
  have hLp := (fun {T : ℝ} {u : VelocityField}
      hu {K : Set Space} hK
      (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space => u (t, x)) ⊆ K)
      {t : ℝ} ht ↦ ((CompactTimeIntegral.continuous_slice hu ht).memLp_of_hasCompactSupport
      (hasCompactSupport_slice hK hsupp ht) : MemLp (fun x => u (t, x)) 3 volume)) hu hK hsupp ht
  refine ⟨hLp, ?_⟩
  rw [(fun {f : Space → Space}
      (hf : MemLp f 3 volume) ↦ show comparisonLpNorm 3 f = (∫ x, ‖f x‖ ^ 3) ^ (3 : ℝ)⁻¹ by
      have heq := MemLp.eLpNorm_eq_integral_rpow_norm
        (p := (3 : ℝ≥0∞)) (by norm_num) (by norm_num) hf
      norm_num only [ENNReal.toReal_ofNat] at heq
      rw [comparisonLpNorm, heq, ENNReal.toReal_ofReal]
      · aesop
      · positivity) hLp]
  apply Real.rpow_le_rpow (integral_nonneg (fun x => by positivity)) _ (by positivity)
  exact (le_abs_self _).trans ((hC t ht).trans (le_max_left _ _))

/-- Sufficiently large cutoffs have exactly zero derivative in the direction
of the compactly supported candidate, at every spatial point. -/
theorem exists_radius_weight_derivative_zero {T} {u : VelocityField}
    {K} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space => u (t, x)) ⊆ K) :
    ∃ R₀, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      fderiv ℝ (ComparisonCutoffs.weight R) x (u (t, x)) = 0 := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max 1 (C + 1), le_max_left _ _, ?_⟩
  intro R hR t ht x
  by_cases hx : x ∈ K
  · have hxR : ‖x‖ < R :=
      lt_of_le_of_lt (hC x hx) ((lt_add_one C).trans_le ((le_max_right _ _).trans hR))
    rw [(fun {R : ℝ} hR
      {x : Space} (hx : ‖x‖ < R) ↦ show fderiv ℝ (ComparisonCutoffs.weight R) x = 0 by
        rw [(show ComparisonCutoffs.weight R =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
            exact ComparisonCutoffs.weight_eq_one hR hy.le).fderiv_eq, fderiv_const_apply]) (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR) : 0 < R) hxR]
    rfl
  · have hA : u (t, x) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => u (t, y))
        (fun h => hx (hsupp t ht h))
    rw [hA, map_zero]

/-- On a compact time interval, smoothness and one fixed compact spatial
support already imply the target's uniform finite-energy condition. -/
theorem uniformFiniteEnergy_of_compact_slab {T} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) {K} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space => u (t, x)) ⊆ K) :
    UniformFiniteEnergy (Icc (0 : ℝ) T) u := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (show ContinuousOn (fun t => ∫ x, ‖u (t, x)‖ ^ 2)
      (Icc (0 : ℝ) T) by
      apply CompactTimeIntegral.continuousOn_integral
        (F := fun z => ‖u z‖ ^ 2) hK (hu.continuousOn.norm.pow 2)
      intro t ht x hx
      simp [(image_eq_zero_of_notMem_tsupport (f := fun y => u (t, y))
          (fun h => hx (hsupp t ht h)) : u (t, x) = 0), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  refine ⟨(1 / 2 : ℝ) * max C 0, by positivity, ?_⟩
  intro t ht
  have hLp : MemLp (fun x => u (t, x)) 2 volume :=
    (CompactTimeIntegral.continuous_slice hu.continuousOn ht).memLp_of_hasCompactSupport
      (hasCompactSupport_slice hK hsupp ht)
  refine ⟨(memLp_two_iff_integrable_sq_norm hLp.1).1 hLp, ?_⟩
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hC t ht).trans (le_max_left _ _)) : (∫ x, ‖u (t, x)‖ ^ 2) ≤ max C 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)

end NavierStokesR3.CompactComparisonBounds
