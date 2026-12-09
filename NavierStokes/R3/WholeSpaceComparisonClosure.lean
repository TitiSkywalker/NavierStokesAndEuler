module

public import NavierStokes.R3.ComparisonYoung
public import NavierStokes.R3.LocalizedFluxEstimates
public import NavierStokes.R3.WholeSpaceEnergyLimit
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Real

@[expose] public section

/-!
# Closing the whole-space comparison estimate

This module isolates the final PDE energy calculation. Its explicit pressure
flux hypothesis is discharged by the pressure reconstruction modules in the
whole-space uniqueness theorem; it is not a competitor hypothesis.
-/


noncomputable section

open Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace NavierStokesR3.WholeSpaceComparisonClosure
open scoped ContDiff BigOperators InnerProductSpace

open ProblemStatement Comparison ComparisonCutoffs
open NavierStokes.ProblemStatement (spatialDerivative spatialDivergence)
open NavierStokes.PeriodicUniqueness (spatial_smooth time_differentiable_at_interior)

def pressureEnvelope (R A B : ℝ) : ℝ :=
  (B ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
    R ^ (-7 / 4 : ℝ) * B ^ (3 / 4 : ℝ)

/-- Once the pressure flux has been estimated from the equations, compact
localized integration, Sobolev, Young and Gronwall imply equality everywhere.
All constants precede the radius and time quantifiers. -/
theorem eq_of_pressure_flux_bound {T M G CP R₀ : ℝ}
    {u v : VelocityField} {p q : PressureField}
    (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hG0 : 0 ≤ G) (hCP0 : 0 ≤ CP)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hwu : ∀ t ∈ Icc (0 : ℝ) T, MemLp (fun x => (u - v) (t, x)) 2 volume)
    (hM : ∀ t ∈ Icc (0 : ℝ) T, comparisonLpNorm 2 (fun x => (u - v) (t, x)) ≤ M)
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖spatialDerivative u t x‖ ≤ G)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      navierStokesResidual 1 u p t x = navierStokesResidual 1 v q t x)
    (hzero : ∀ x, u (0, x) = v (0, x))
    (hvanish : ∀ R ≥ R₀, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      fderiv ℝ (weight R) x (u (t, x)) = 0)
    (hpressure : ∀ R ≥ 1, ∀ t ∈ Ioo (0 : ℝ) T,
      |∫ x : Space, (p - q) (t, x) * fderiv ℝ (weight R) x ((u - v) (t, x))| ≤
        CP * pressureEnvelope R (dissipationRoot (cutoff R) (u - v) t)
          (cutoffL6 (cutoff R) (u - v) t)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  let C0 := LocalizedFluxEstimates.weightLaplacianConstant * M ^ 2 / 2
  let C1 := 4 * derivativeConstant 1 * M ^ (3 / 2 : ℝ)
  obtain ⟨D, hD, hE⟩ := ComparisonRateBound.exists_uniform_rate_bound (show 0 ≤ C0 by
      dsimp [C0]
      exact div_nonneg (mul_nonneg
        LocalizedFluxEstimates.weightLaplacianConstant_pos.le (sq_nonneg M)) (by norm_num)) (show 0 ≤ C1 by
      dsimp [C1]
      exact mul_nonneg (mul_nonneg (by norm_num) (derivativeConstant_pos 1).le)
        (rpow_nonneg hM0 _)) hCP0
    WeightedSobolev.weightedSobolevConstant_pos.le
    (mul_nonneg (derivativeConstant_pos 1).le hM0)
  intro t ht x
  exact sub_eq_zero.1 ((show ∀ t ∈ Icc (0 : ℝ) T, ∀ x, (u - v) (t, x) = 0 by
      apply WholeSpaceEnergyLimit.eq_zero_of_weighted_rate_bound (K := 2 * G) (C := D) (R₀ := R₀)
        hT (mul_nonneg (by norm_num) hG0) hD (hu.sub hv)
      · intro t ht
        exact (memLp_two_iff_integrable_sq_norm (hwu t ht).aestronglyMeasurable).1 (hwu t ht)
      · intro x
        simp [hzero x, sub_self]
      · intro R hR t ht
        have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
        have hA : 0 < R := zero_lt_one.trans_le hR1
        have hC : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
        have hut := spatial_smooth hu hC
        have hvt := spatial_smooth hv hC
        have hwt := hut.sub hvt
        have hw2 := hwu t hC
        let A := dissipationRoot (cutoff R) (u - v) t
        let B := cutoffL6 (cutoff R) (u - v) t
        have hB : 0 ≤ B := ENNReal.toReal_nonneg
        have hm : 0 ≤ comparisonLpNorm 2 (fun x => (u - v) (t, x)) := ENNReal.toReal_nonneg
        apply hE R hR1 A (sqrt_nonneg _ : 0 ≤ A) B hB (show B ≤ WeightedSobolev.weightedSobolevConstant *
            (A + (derivativeConstant 1 * M) / R) by
            apply (WeightedSobolev.cutoffL6_le
                ((cutoff_smooth R).of_le (by simp)) (cutoff_hasCompactSupport hA)
                (hwt.of_le (by simp)) hw2 (cutoff_nonneg R) (cutoff_le_one R)
                (div_nonneg (derivativeConstant_pos 1).le hA.le) (cutoff_fderiv_le hA)).trans
            apply mul_le_mul_of_nonneg_left _ WeightedSobolev.weightedSobolevConstant_pos.le
            apply add_le_add_right
            calc
              derivativeConstant 1 / R * comparisonLpNorm 2 (fun x => (u - v) (t, x)) ≤
                  derivativeConstant 1 / R * M := mul_le_mul_of_nonneg_left (hM t hC)
                    (div_nonneg (derivativeConstant_pos 1).le hA.le)
              _ = _ := by ring)
          (weightedEnergy (weight R) (u - v) t) (weightedEnergyRate (weight R) (u - v) t) G
        rw [(show A ^ 2 = weightedDissipation (weight R) (u - v) t by
            apply sq_sqrt
            exact LocalizedDifferenceEnergy.weightedDissipation_nonneg (weight_nonneg R) _ _), (LocalizedDifferenceEnergy.difference_energy_balance
            (weight_smooth R) (weight_hasCompactSupport hA) hut hvt
            (spatial_smooth hp hC) (spatial_smooth hq hC)
            (time_differentiable_at_interior hu ht) (time_differentiable_at_interior hv ht)
            (hdu t ht) (hdv t ht) (hNS t ht))]
        convert! (add_le_add (add_le_add
            (add_le_add (LocalizedFluxEstimates.neg_coupling_le_weightedEnergy
                (u := u) (w := u - v) (t := t)
                (weight_smooth R).continuous (weight_hasCompactSupport hA) (weight_nonneg R)
                (hut.of_le (by simp)) hwt.continuous (hG t hC)) (mul_le_mul_of_nonneg_left ((le_abs_self (∫ x : Space, ‖(u - v) (t, x)‖ ^ 2 *
                    ∑ i : Fin 3, partialD i (partialD i (weight R)) x)).trans (show |∫ x : Space, ‖(u - v) (t, x)‖ ^ 2 *
                      ∑ i : Fin 3, partialD i (partialD i (weight R)) x| ≤
                      LocalizedFluxEstimates.weightLaplacianConstant * M ^ 2 / R ^ 2 by
                        apply ((LocalizedFluxEstimates.weight_laplacian_flux_bound hA hw2).2).trans
                        calc
                          _ ≤ (LocalizedFluxEstimates.weightLaplacianConstant / R ^ 2) * M ^ 2 :=
                            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (hM t hC) 2)
                              (div_nonneg LocalizedFluxEstimates.weightLaplacianConstant_pos.le (sq_nonneg _))
                          _ = _ := by ring)) (by norm_num : (0 : ℝ) ≤ 1 / 2)))
            (mul_le_mul_of_nonneg_left ((le_abs_self (∫ x : Space, ‖(u - v) (t, x)‖ ^ 2 *
                fderiv ℝ (weight R) x (v (t, x)))).trans (show |∫ x : Space, ‖(u - v) (t, x)‖ ^ 2 *
                  fderiv ℝ (weight R) x (v (t, x))| ≤
                  (8 * derivativeConstant 1 * M ^ (3 / 2 : ℝ)) / R * B ^ (3 / 2 : ℝ) by
                    apply ((LocalizedFluxEstimates.transport_flux_bound
                        ((cutoff_smooth R).of_le (by simp)) (cutoff_hasCompactSupport hA)
                        hut.continuous hvt.continuous hw2 (cutoff_nonneg R) (cutoff_le_one R)
                        (div_nonneg (derivativeConstant_pos 1).le hA.le) (cutoff_fderiv_le hA)
                        (hvanish R ((le_max_right _ _).trans hR) t hC)).2).trans
                    calc
                      _ ≤ (8 * (derivativeConstant 1 / R)) * M ^ (3 / 2 : ℝ) * B ^ (3 / 2 : ℝ) := by
                        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hB _)
                        exact mul_le_mul_of_nonneg_left
                          (rpow_le_rpow hm (hM t hC) (by norm_num))
                          (mul_nonneg (by norm_num) (div_nonneg (derivativeConstant_pos 1).le hA.le))
                      _ = _ := by ring)) (by norm_num : (0 : ℝ) ≤ 1 / 2))) ((le_abs_self _).trans (hpressure R hR1 t ht) : (∫ x : Space, (p - q) (t, x) *
              fderiv ℝ (weight R) x ((u - v) (t, x))) ≤ CP * pressureEnvelope R A B)) using 1
        dsimp [C0, pressureEnvelope]
        ring) t ht x)

end NavierStokesR3.WholeSpaceComparisonClosure
