module

public import Euler.HeatGradientEnergy
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact L² Hessian coercivity from actual commuting strong derivatives. -/

noncomputable section

namespace EulerHeatGradientEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevLaplacian EulerSobolevHeatGenerator

variable (period : ℝ) [Fact (0 < period)]

/-- The actual sum of all sixteen second-coordinate L² energies. -/
def hessianEnergy (u : SobolevSpace period 2) : ℝ :=
  ∑ j, ∑ i, ‖value period (derivativeOperator period 0 i
    (derivativeOperator period 1 j u))‖^2

/-- The sum of the genuine gradient-Laplacian pairings is minus the Laplacian norm squared. -/
theorem laplacian_gradient_pairing (u : SobolevSpace period 3) :
    (∑ j, ⟪value period (derivativeOperator period 2 j u),
      value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ) =
      -‖laplacianEvaluation period 3 (by norm_num) u‖^2 := by
  have hp := gradient_pairing period (truncateOperator period 2 u) (laplacianOperator period 1 u)
  rw [(show laplacianEvaluation period 2 (by norm_num) (truncateOperator period 2 u) =
      laplacianEvaluation period 3 (by norm_num) u by
      simp only [laplacianEvaluation_apply]
      rfl), laplacianOperator_value, real_inner_self_eq_norm_sq] at hp
  exact hp

/-- All genuine second-coordinate derivatives are controlled exactly by the Laplacian. -/
theorem hessianEnergy_eq_laplacian (u : SobolevSpace period 3) :
    hessianEnergy period (truncateOperator period 2 u) =
      ‖laplacianEvaluation period 3 (by norm_num) u‖^2 := by
  calc
    _ = ∑ j, -⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ :=
      Finset.sum_congr rfl (fun j _ => (fun u j ↦ show (∑ i, ‖value period (derivativeOperator period 1 i (derivativeOperator period 2 j u))‖^2) =
        -⟪value period (derivativeOperator period 2 j u),
          value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ by
          have h := gradient_pairing period (derivativeOperator period 2 j u)
            (truncateOperator period 1 (derivativeOperator period 2 j u))
          rw [(show laplacianEvaluation period 2 (by norm_num) (derivativeOperator period 2 j u) =
              value period (derivativeOperator period 0 j (laplacianOperator period 1 u)) by rw [← laplacianOperator_value, laplacian_derivative]), value_truncateOperator] at h
          convert (h.trans (congrArg Neg.neg (real_inner_comm (F := LiftL2 period)
              (value period (derivativeOperator period 2 j u))
              (value period (derivativeOperator period 0 j (laplacianOperator period 1 u)))))) using 1
          apply Finset.sum_congr rfl
          intro i _
          exact (real_inner_self_eq_norm_sq (value period (derivativeOperator period 1 i
            (derivativeOperator period 2 j u)))).symm) u j)
    _ = -(∑ j, ⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ) :=
      Finset.sum_neg_distrib _
    _ = _ := by
      simp only [laplacian_gradient_pairing, neg_neg]

end EulerHeatGradientEnergy
