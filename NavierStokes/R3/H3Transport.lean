module

public import NavierStokes.R3.H3Products
public import NavierStokes.R3.H3UniformApproximation
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! # Divergence-free transport for weak H³ limits

The compact smooth approximants need not themselves be divergence-free.
Their divergence terms converge to the zero weak divergence of the limit.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison
open scoped ContDiff Topology BigOperators InnerProductSpace

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness

private def transportProduct (i : Fin 3) : Space →L[ℝ] Space →L[ℝ] Space :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (EuclideanSpace.proj i)

private theorem transportProduct_apply i v w :
    transportProduct i v w = (v i) • w := rfl

private def realInnerBilinear : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ

private theorem realInnerBilinear_apply v w :
    realInnerBilinear v w = ⟪v, w⟫_ℝ := rfl

private theorem compact_transport {w v : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v)
    (hcw : HasCompactSupport w) (hcv : HasCompactSupport v) :
    2 * (∑ i, ∫ x, v x i * ⟪w x, spatialPartial i w x⟫_ℝ) =
      -(∑ i, ∫ x, ‖w x‖ ^ 2 * spatialPartial i v x i) := by
  have h := CompactEnergy.integral_fderiv_apply (hw.norm_sq ℝ) hv hcv
  simp_rw [(fun x ↦ show fderiv ℝ (‖w ·‖ ^ 2) x (v x) =
      2 * ∑ i, v x i * ⟪w x, spatialPartial i w x⟫_ℝ by
      rw [fderiv_normsq hw]
      rw [(show fderiv ℝ w x (v x) = ∑ i, (v x i) • spatialPartial i w x by
          calc
            fderiv ℝ w x (v x) = fderiv ℝ w x (∑ i, (v x i) • coordinateVector i) :=
              congrArg (fderiv ℝ w x) (sum_coordinates (v x)).symm
            _ = _ := by simp [map_sum, map_smul, spatialPartial]), inner_sum]
      simp [inner_smul_right])] at h
  rw [(funext (fun _ => Finset.mul_sum _ _ _) : (fun x => ‖w x‖ ^ 2 * ∑ i, spatialPartial i v x i) =
      (fun x => ∑ i, ‖w x‖ ^ 2 * spatialPartial i v x i))] at h
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (fun i ↦ (((component_contDiff hv i).continuous.mul
        (hw.inner ℝ (spatial_partial_contDiff hw i)).continuous).integrable_of_hasCompactSupport
        (CompactEnergy.compact_component hcv i).mul_right : Integrable (fun x => v x i * ⟪w x, spatialPartial i w x⟫_ℝ))) i),
      integral_finsetSum _ (fun i _ => (fun i ↦ (((hw.continuous.norm.pow 2).mul
          (component_contDiff (spatial_partial_contDiff hv i) i).continuous).integrable_of_hasCompactSupport
          (CompactEnergy.compact_norm_sq hcw).mul_right : Integrable (fun x => ‖w x‖ ^ 2 * spatialPartial i v x i))) i)] at h
  exact h

end NavierStokesR3.H3Comparison
