module

public import NavierStokes.GenericFactorSupport
public import NavierStokes.GenericTupleRealization
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

noncomputable section

namespace NavierStokes.GenericTupleRealization

open Set Filter ProblemStatement GenericSolenoidalRealization GenericDifferentialPolynomial
open GenericRealizationBounds GenericRealization SolenoidalDiagonal
open scoped Topology ContDiff BigOperators

private theorem spatialCurl_sum_on {U} (hU : IsOpen U)
    {A : ℕ → VelocityField} (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    N {w} (hw : w ∈ U) :
    SpatialCurl.spatialCurl (∑ j ∈ Finset.range N, A j ·) w =
      ∑ j ∈ Finset.range N, SpatialCurl.spatialCurl (A j) w := by
  simpa [SpatialCurl.spatialCurl, SpatialCurl.curl, map_sum] using
    congrArg SpatialCurl.curlLinear (fderiv_fun_sum (show ∀ j ∈ Finset.range N, DifferentiableAt ℝ (fun x => A j (w.1, x)) w.2 by
        intro j _
        exact (((hA j).contDiffAt (hU.mem_nhds hw)).comp w.2
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)))

end NavierStokes.GenericTupleRealization
