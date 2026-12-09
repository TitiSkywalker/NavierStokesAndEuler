module

public import Euler.ClassicalDivergence
public import Euler.GraphPressurePotential
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open EuclideanSpace

@[expose] public section

/-! Genuine lifted divergence-free fields remain divergence-free on the oscillating graph. -/

noncomputable section

namespace EulerGraphDivergence

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerClassicalDivergence EulerGraphPullback EulerGraphPressurePotential
  EulerTransportDerivatives EulerLiftedWeakDerivative
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The physical graph of an actual smooth representative of a lifted solenoidal L² field is classically divergence-free. -/
theorem divergenceFree_graph κ k (hκ : k*κ=1) m
    u (hu : u ∈ divergenceFreeSpace period κ m)
    g
    (hrep : (u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, (∑ i,
      (fderiv ℝ (fun y => g (cylinderGraph period k m y)) x (single i 1)) i) = 0 := by
  let P : LiftTangent → Vector3 := localFieldLift period g 0
  intro x
  calc
    _ = ∑ i, k*(fieldDerivative period (coordinateDirection κ m i) g (cylinderGraph period k m x)) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← (show (fun y => P (graphMap k m y)) = fun y => g (cylinderGraph period k m y) by
          funext y
          simp [P,localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add,graphMap_apply,cylinderGraph]),graph_fderiv P k κ hκ m x (single i 1) ((hg 0).differentiable (by simp) _),(fun i ↦ show liftedDirection κ m (single i 1) = coordinateDirection κ m i by simp [liftedDirection_apply,coordinateDirection,inner_single_right]),(show fderiv ℝ P (graphMap k m x) =
      fderiv ℝ (localFieldLift period g (cylinderGraph period k m x)) 0 by
          simpa [coveringMap,graphMap_apply,cylinderGraph] using ((fderiv_localFieldLift_cover period g (graphMap k m x)).symm))]
      rfl
    _ = k*(∑ i, (fieldDerivative period (coordinateDirection κ m i) g (cylinderGraph period k m x)) i) :=
      (Finset.mul_sum ..).symm
    _ = 0 := by rw [(divergenceFree_classical_divergence_zero period κ m u hu g hrep hg
        (cylinderGraph period k m x)),mul_zero]

end EulerGraphDivergence
