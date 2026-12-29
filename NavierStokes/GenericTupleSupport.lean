module
public import NavierStokes.GenericTupleRealization
public import NavierStokes.GenericFactorSupport
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.GenericTupleRealization

open Set Filter ProblemStatement GenericSolenoidalRealization GenericDifferentialPolynomial
open GenericRealizationBounds GenericRealization SolenoidalDiagonal
open scoped Topology ContDiff BigOperators

private theorem spatialCurl_sum_on {U : Set SpaceTime} (hU : IsOpen U)
    {A : ℕ → VelocityField} (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (N : ℕ) {w : SpaceTime} (hw : w ∈ U) :
    SpatialCurl.spatialCurl (fun y => ∑ j ∈ Finset.range N, A j y) w =
      ∑ j ∈ Finset.range N, SpatialCurl.spatialCurl (A j) w := by
  have hd : ∀ j ∈ Finset.range N, DifferentiableAt ℝ (fun x : Space => A j (w.1, x)) w.2 := by
    intro j _
    exact (((hA j).contDiffAt (hU.mem_nhds hw)).comp w.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  simpa only [SpatialCurl.spatialCurl, SpatialCurl.curl, map_sum] using
    congrArg SpatialCurl.curlLinear (fderiv_fun_sum hd)

end NavierStokes.GenericTupleRealization
