module

public import NavierStokes.R3.PressureFluxIdentity
public import NavierStokes.R3.PressureRecovery
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# The actual pressure flux equals the canonical pressure flux

The scalar gradient identification is supplied by the proved pressure recovery
theorem. The only compact support in this identity is that of the cutoff.
-/


noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokesR3.ActualPressureFlux
open scoped BigOperators ContDiff

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness
open Comparison PressureRecovery PressureFluxIdentity

theorem difference_slice_smooth {T t} {u v} {p q}
    (H : Hypotheses T u v p q) (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (fun x => (u - v) (t, x)) :=
  spatial_smooth (H.smooth_u.sub H.smooth_v) (Ioo_subset_Icc_self ht)

theorem actual_pressure_flux_integrable {T t} {u v} {p q}
    (H : Hypotheses T u v p q) (ht : t ∈ Ioo 0 T) {χ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    Integrable (fun x => (p - q) (t, x) * fderiv ℝ χ x ((u - v) (t, x))) :=
  integrable_pressure_flux hχ
    (spatial_smooth (H.smooth_p.sub H.smooth_q) (Ioo_subset_Icc_self ht))
    (difference_slice_smooth H ht) hcχ

/-- The pressure flux of the actual difference equation has the canonical
Riesz-pairing representation, with no additional pressure hypothesis. -/
theorem pressure_flux_eq_canonical {T t} {u v} {p q}
    (H : Hypotheses T u v p q) ht {χ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    (∫ x, (p - q) (t, x) * fderiv ℝ χ x ((u - v) (t, x))) =
      (∑ i, ∑ j, pressurePair i j (tensorDiff u v t i j)
        (realTest (fun x => fderiv ℝ χ x ((u - v) (t, x)))
          (fluxFunction_smooth hχ (difference_slice_smooth H ht))
          (fluxFunction_hasCompactSupport hcχ (fun x : Space => (u - v) (t, x))))).re := by
  obtain ⟨_M, _hM, hg⟩ := H.tensor_bound
  exact pressure_flux_eq_of_gradient_identification
    (spatial_smooth (H.smooth_p.sub H.smooth_q) (Ioo_subset_Icc_self ht))
    hχ (difference_slice_smooth H ht) hcχ
    (fun i j => (hg t (Ioo_subset_Icc_self ht) i j).1) (show ∀ x,
      (∑ k, partialD k (fun y => (u - v) (t, y)) x k) = 0 by
        intro x
        change spatialDivergence (u - v) t x = 0
        rw [spatialDivergence_sub (spatial_smooth H.smooth_u (Ioo_subset_Icc_self ht))
          (spatial_smooth H.smooth_v (Ioo_subset_Icc_self ht)),
          H.div_u t ht, H.div_v t ht, sub_self])
    (fun k ψ hψ hcψ => gradient_recovery H ht hψ hcψ k)

end NavierStokesR3.ActualPressureFlux
