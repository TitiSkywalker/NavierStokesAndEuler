module

public import Euler.HeatHessianEnergy
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open Finset

@[expose] public section

/-! A genuine H² bound by H¹ and the cylinder Laplacian, used in strong maximal-regularity limits. -/

noncomputable section

namespace EulerSobolevEllipticBound

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeatGenerator EulerHeatGradientEnergy

variable (period : ℝ) [Fact (0 < period)]

/-- The actual finite Sobolev elliptic estimate has no Fourier or inverse-operator assumption. -/
theorem H2_norm_sq_le_laplacian (u : SobolevSpace period 3) :
    ‖truncateOperator period 2 u‖^2 ≤ ‖restrictOperator period (by norm_num : 1 ≤ 3) u‖^2 +
      ‖laplacianEvaluation period 3 (by norm_num) u‖^2 := by
  have h := (fun u ↦ show ‖u‖^2 ≤ ‖truncateOperator period 1 u‖^2 + hessianEnergy period u by
      have hh : 0 ≤ hessianEnergy period u := sum_nonneg (fun j _ =>
        sum_nonneg (fun i _ => sq_nonneg _))
      have hB : 0 ≤ ‖truncateOperator period 1 u‖^2 + hessianEnergy period u :=
        add_nonneg (sq_nonneg _) hh
      apply (Real.le_sqrt (norm_nonneg u) hB).1
      change ‖u.val‖ ≤ _
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      rintro ⟨⟨n, hn⟩, w⟩
      apply Real.le_sqrt_of_sq_le
      by_cases hA : n ≤ 1
      · have hC : ‖u.val ⟨⟨n, hn⟩, w⟩‖ ≤ ‖truncateOperator period 1 u‖ :=
                word_norm_le period (truncateOperator period 1 u) ⟨⟨n, Nat.lt_succ_of_le hA⟩, w⟩
        nlinarith only [norm_nonneg (u.val ⟨⟨n, hn⟩, w⟩), norm_nonneg (truncateOperator period 1 u), hh, hB, hn, hA, hC]
      · have hn2 : n = 2 := by omega
        subst n
        exact ((fun u w ↦ show ‖word period u (le_refl 2) w‖^2 ≤ hessianEnergy period u by
            rw [(show word period u (le_refl 2) w =
                value period (derivativeOperator period 0 (w 0) (derivativeOperator period 1 (w 1) u)) by
                change u.val ⟨⟨2, _⟩, w⟩ = u.val ⟨⟨2, _⟩, Fin.snoc (Fin.snoc Fin.elim0 (w 0)) (w 1)⟩
                rw [(show Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 4) (w 0)) (w 1) = w by
                    funext i
                    fin_cases i <;> rfl)])]
            exact (single_le_sum (fun i _ => sq_nonneg
              ‖value period (derivativeOperator period 0 i (derivativeOperator period 1 (w 1) u))‖)
              (mem_univ (w 0))).trans
              (single_le_sum (fun j _ => sum_nonneg (fun i _ => sq_nonneg
                ‖value period (derivativeOperator period 0 i (derivativeOperator period 1 j u))‖))
                (mem_univ (w 1)))) u w).trans (le_add_of_nonneg_left (sq_nonneg _))) (truncateOperator period 2 u)
  simp only [hessianEnergy_eq_laplacian] at h
  exact h

end EulerSobolevEllipticBound
