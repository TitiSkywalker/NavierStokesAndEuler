module

public import Euler.PacketCrossProduct
public import Euler.MeanBoundaryOperator
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
The finite-dimensional algebra in the curl Piola identity.  Antisymmetrizing
`Fᵀ A F` transforms by the actual adjugate of `F`.  In particular, a
determinant-one change of variables transforms curl by `F⁻¹`.
-/

noncomputable section

namespace EulerPacketPiola

open EulerSmoothLimit EulerMeanBoundary Matrix InnerProductSpace

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def matrixAntisym (A : Mat3) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

def operatorMatrix (A : Space →L[ℝ] Space) : Mat3 :=
  fun i j => (A (EuclideanSpace.single j 1)) i

theorem operatorMatrix_apply (A : Space →L[ℝ] Space) (x : Space) (i : Fin 3) :
    (A x) i = (operatorMatrix A).mulVec (WithLp.ofLp x) i := by
  calc
    (A x) i = (A (∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ))) i := by rw [(show (∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ)) = x by
        ext j
        simp [Pi.single_apply])]
    _ = (operatorMatrix A).mulVec (WithLp.ofLp x) i := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

theorem operatorMatrix_comp (A B : Space →L[ℝ] Space) :
    operatorMatrix (A.comp B) = operatorMatrix A * operatorMatrix B := by
  ext i j
  exact operatorMatrix_apply A (B (EuclideanSpace.single j 1)) i

theorem operatorMatrix_id : operatorMatrix (ContinuousLinearMap.id ℝ Space) = 1 := by
  ext i j
  simp [operatorMatrix, Matrix.one_apply]

theorem matrixAntisym_operator (A : Space →L[ℝ] Space) :
    matrixAntisym (operatorMatrix A) = WithLp.ofLp (curlMatrix A) :=
  List.ofFn_inj.mp rfl

/-- Algebraic Piola curl identity for a genuine first derivative in label coordinates. -/
theorem curlMatrix_piola (F : Space ≃L[ℝ] Space)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1)
    (B : Space →L[ℝ] Space) :
    curlMatrix (F.toContinuousLinearMap.adjoint.comp B) =
      F.symm (curlMatrix (B.comp F.symm.toContinuousLinearMap)) := by
  have h := (fun (A : Space →L[ℝ] Space) ↦ show curlMatrix (F.toContinuousLinearMap.adjoint.comp (A.comp F.toContinuousLinearMap)) =
   F.symm (curlMatrix A) by
      have hm := (fun (F A : Mat3) ↦ show matrixAntisym (F.transpose * A * F) = F.adjugate.mulVec (matrixAntisym A) by
          ext i
          fin_cases i <;>
            norm_num [matrixAntisym, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three,
              Matrix.cons_val_two] <;>
            ring) (operatorMatrix F.toContinuousLinearMap) (operatorMatrix A)
      rw [(show (operatorMatrix F.toContinuousLinearMap).adjugate =
       operatorMatrix F.symm.toContinuousLinearMap by
          calc
            (operatorMatrix F.toContinuousLinearMap).adjugate =
                (operatorMatrix F.toContinuousLinearMap).adjugate *
                  (operatorMatrix F.toContinuousLinearMap * operatorMatrix F.symm.toContinuousLinearMap) := by
              rw [(fun (F : Space ≃L[ℝ] Space) ↦ show operatorMatrix F.toContinuousLinearMap * operatorMatrix F.symm.toContinuousLinearMap = 1 by
                  rw [← operatorMatrix_comp]
                  rw [(show F.toContinuousLinearMap.comp F.symm.toContinuousLinearMap =
                      ContinuousLinearMap.id ℝ Space by ext x; simp), operatorMatrix_id]), Matrix.mul_one]
            _ = ((operatorMatrix F.toContinuousLinearMap).adjugate *
                  operatorMatrix F.toContinuousLinearMap) * operatorMatrix F.symm.toContinuousLinearMap :=
              (Matrix.mul_assoc _ _ _).symm
            _ = operatorMatrix F.symm.toContinuousLinearMap := by
              rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul])] at hm
      ext i
      change (curlMatrix (F.toContinuousLinearMap.adjoint.comp (A.comp F.toContinuousLinearMap))) i =
        (F.symm.toContinuousLinearMap (curlMatrix A)) i
      rw [operatorMatrix_apply F.symm.toContinuousLinearMap (curlMatrix A) i]
      have he := congrFun hm i
      rw [Matrix.mul_assoc, ← (fun (A : Space →L[ℝ] Space) ↦ show operatorMatrix A.adjoint = (operatorMatrix A).transpose by
          ext i j
          simpa only [operatorMatrix, Matrix.transpose_apply, EuclideanSpace.inner_single_left,
            EuclideanSpace.inner_single_right, conj_trivial, one_mul] using (A.adjoint_inner_right (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))), ← operatorMatrix_comp, ← operatorMatrix_comp,
        matrixAntisym_operator, matrixAntisym_operator] at he
      exact he) (B.comp F.symm.toContinuousLinearMap)
  rw [(show (B.comp F.symm.toContinuousLinearMap).comp F.toContinuousLinearMap = B by
      ext x
      simp)] at h
  exact h

end EulerPacketPiola
