module

public import Euler.LpFiniteTensorReconstruction
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Finset

@[expose] public section

/-!
# Bounding a tensor by the energies of its coordinate evaluations

The reconstruction map is fixed in each derivative order.  Its operator norm
therefore gives a finite constant converting the sum of the scalar coordinate
energies into a bound for the literal tensor norm.
-/

noncomputable section

namespace EulerComparatorRecovery

open EulerSmoothLimit EulerLpFiniteTensor

/-- A tensor's squared operator norm is bounded by the sum of the squared
scalar coordinate evaluations, with a constant depending only on its order. -/
theorem tensor_norm_sq_le_coordinate_energy n
    (A : Space [×n]→L[ℝ] Space) :
    ‖A‖ ^ 2 ≤ ‖tensorReassembly (V := Space) n‖ ^ 2 *
      ∑ w : Fin n → Fin 3, ∑ j,
        (A (fun i => direction (w i)) j) ^ 2 := by
  exact (show ‖A‖ ^ 2 ≤ ‖tensorReassembly (V := Space) n‖ ^ 2 *
      ‖tensorCoordinates n A‖ ^ 2 by
      simpa [mul_pow] using
        (sq_le_sq₀ (norm_nonneg A)
          (mul_nonneg (norm_nonneg (tensorReassembly (V := Space) n))
            (norm_nonneg (tensorCoordinates n A)))).2 (show ‖A‖ ≤ ‖tensorReassembly (V := Space) n‖ *
      ‖tensorCoordinates n A‖ by
                simpa [tensorReassembly_coordinates] using
                  (tensorReassembly (V := Space) n).le_opNorm (tensorCoordinates n A))).trans (mul_le_mul_of_nonneg_left
    ((fun {ι : Type} [Fintype ι]
      (v : ι → Space) ↦ show ‖v‖ ^ 2 ≤ ∑ i, ∑ j, (v i j) ^ 2 by
        let S : ℝ := ∑ i, ∑ j, (v i j) ^ 2
        have hS : 0 ≤ S := sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _
        calc
          ‖v‖ ^ 2 ≤ (Real.sqrt S) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).2 (show ‖v‖ ≤ Real.sqrt S by
                apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2
                intro i
                apply (Real.le_sqrt (norm_nonneg _) hS).2
                rw [EuclideanSpace.real_norm_sq_eq]
                exact single_le_sum
                  (fun k _ => sum_nonneg fun j _ => sq_nonneg (v k j))
                  (mem_univ i))
          _ = S := Real.sq_sqrt hS) (tensorCoordinates n A)) (sq_nonneg _))

end EulerComparatorRecovery
