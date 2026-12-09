module

public import Euler.LinearFundamentalPath
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
open Module

@[expose] public section

/-! Jacobi's formula in every finite dimension, and determinant preservation
for the actual linear evolution with trace-free coefficient. -/

noncomputable section


namespace EulerLinearEvolutionDeterminant

open Set Matrix EulerVolterraConvolution EulerLinearDuhamel
open scoped Matrix.Norms.Elementwise

def determinantRows (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def operatorCoordinates :
    (E →L[ℝ] E) →L[ℝ] Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  ((LinearMap.toMatrix (finBasis ℝ E) (finBasis ℝ E)).toLinearMap.comp
    (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

/-- The finite-dimensional Jacobi formula does not assume invertibility. -/
theorem operatorJacobi (F M : ℝ → (E →L[ℝ] E)) S t
    (hF : HasDerivWithinAt F ((M t).comp (F t)) S t) :
    HasDerivWithinAt (fun s => (F s).det)
      (LinearMap.trace ℝ E (M t).toLinearMap * (F t).det) S t := by
  have operatorCoordinates_det (A : E →L[ℝ] E) :
      (operatorCoordinates A).det = A.det := LinearMap.det_toMatrix (finBasis ℝ E) A.toLinearMap
  have operatorCoordinates_trace (A : E →L[ℝ] E) :
      (operatorCoordinates A).trace = LinearMap.trace ℝ E A.toLinearMap := (LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ E) A.toLinearMap).symm
  simpa [operatorCoordinates_det, operatorCoordinates_trace] using ((fun {ι : Type} [Fintype ι] [DecidableEq ι]
        (F M : ℝ → Matrix ι ι ℝ) S t
        (hF : HasDerivWithinAt F (M t * F t) S t) ↦ show HasDerivWithinAt (fun s => (F s).det) ((M t).trace * (F t).det) S t by
        exact ((determinantRows ι).hasFDerivAt (F t) |>.comp_hasDerivWithinAt t hF).congr_deriv (show (determinantRows ι).linearDeriv (F t) (M t * F t) =
            (M t).trace * (F t).det by
            calc
              _ = ∑ i, ((F t).updateRow i ((M t * F t) i)).det :=
                (determinantRows ι).linearDeriv_apply (fun i j => F t i j)
                  (fun i j => (M t * F t) i j)
              _ = _ := ?_
            rw [trace, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [(show (M t * F t) i = ∑ j, M t i j • F t j by
                funext j
                simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]), det_updateRow_sum]
            rfl)) (fun s => operatorCoordinates (F s))
      (fun s => operatorCoordinates (M s)) S t ((HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ)
          (F := E →L[ℝ] E)
          (E := Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) t (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
              (E := E →L[ℝ] E)
              (F := Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ)
              (x := F t) (operatorCoordinates (E := E))) hF).congr_deriv ((fun (A B : E →L[ℝ] E) ↦ show operatorCoordinates (A.comp B) = operatorCoordinates A * operatorCoordinates B by
          exact LinearMap.toMatrix_comp (finBasis ℝ E) (finBasis ℝ E)
            (finBasis ℝ E) A.toLinearMap B.toLinearMap) (M t) (F t))))

end Operators

end EulerLinearEvolutionDeterminant

namespace EulerLinearDuhamel.Evolution

open Set EulerVolterraConvolution EulerLinearEvolutionDeterminant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

theorem det_forward_eq_initial (U : Evolution T hT B)
    (htrace : ∀ t, LinearMap.trace ℝ E (B t).toLinearMap = 0)
    t : (U.forward t).det = (U.forward ⟨0,le_rfl,hT⟩).det := by
  simpa [zero_mul, norm_le_zero_iff, sub_eq_zero, extendPath,
    projIcc_of_mem hT t.property, projIcc_of_mem hT ⟨le_rfl,hT⟩] using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (show ∀ s ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt (fun r => (extendPath T hT U.forward r).det) 0 (Icc 0 T) s by
          intro s hs
          simpa [extendPath, htrace, zero_mul] using (operatorJacobi (extendPath T hT U.forward) (extendPath T hT B)
              (Icc 0 T) s (by
                simpa [extendPath, projIcc_of_mem hT hs] using (U.derivative ⟨s,hs⟩))))
        (fun s hs => by simp) (convex_Icc (0 : ℝ) T)
        (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) t.property)

end EulerLinearDuhamel.Evolution

namespace EulerLinearDuhamel

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem constructedEvolution_det_one T hT
    (B : C(Icc (0 : ℝ) T,E →L[ℝ] E))
    (htrace : ∀ t, LinearMap.trace ℝ E (B t).toLinearMap = 0)
    t : ((constructedEvolution T hT B).forward t).det = 1 := by
  rw [(constructedEvolution T hT B).det_forward_eq_initial htrace t,
    constructedEvolution_initial]
  exact LinearMap.det_id

end EulerLinearDuhamel
