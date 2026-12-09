module

public import Euler.SobolevWordBlockCoordinates
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open Fin

@[expose] public section

/-! Actual higher Sobolev norms controlled by lower norms and finitely many top derivative blocks. -/

noncomputable section

namespace EulerSobolevTopBlocks

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevWordBlocks

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine complete H^(q+2) norm is controlled by H^(q+1) and all order-q H² derivative blocks. -/
theorem top_blocks_norm_sq q u :
    ‖u‖^2 ≤ ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖^2 +
      ∑ w, ‖wordBlock period 2 q w u‖^2 := by
  have hC : 0 ≤ ∑ w, ‖wordBlock period 2 q w u‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (Real.le_sqrt (norm_nonneg u) (add_nonneg (sq_nonneg _) hC : 0 ≤ ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖^2 +
      ∑ w, ‖wordBlock period 2 q w u‖^2)).1
  change ‖u.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  rintro ⟨⟨n, hn⟩, w⟩
  apply Real.le_sqrt_of_sq_le
  by_cases hB : n ≤ 1+q
  · have hA : ‖u.val ⟨⟨n, hn⟩, w⟩‖ ≤ ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖ :=
      word_norm_le period (restrictOperator period (by omega : 1+q ≤ 2+q) u)
        ⟨⟨n, Nat.lt_succ_of_le hB⟩, w⟩
    nlinarith [norm_nonneg (u.val ⟨⟨n, hn⟩, w⟩), norm_nonneg (restrictOperator period (by omega : 1+q ≤ 2+q) u)]
  · have hn2 : n = 2+q := by omega
    subst n
    change ‖word period u (le_refl (2+q)) w‖^2 ≤ _
    rw [((fun q u w ↦ show word period u (le_refl (2+q)) w =
        word period (wordBlock period 2 q (fun i => w (natAdd 2 i)) u) (le_refl 2)
          (fun i => w (castAdd q i)) by rw [wordBlock_word, append_castAdd_natAdd]) q u w)]
    have hA := word_norm_le period (wordBlock period 2 q (fun i => w (natAdd 2 i)) u)
      (⟨⟨2, by omega⟩, fun i => w (castAdd q i)⟩ : SobolevWord 2)
    change ‖word period (wordBlock period 2 q (fun i => w (natAdd 2 i)) u)
      (le_refl 2) (fun i => w (castAdd q i))‖ ≤ _ at hA
    have hs := Finset.single_le_sum (fun v _ => sq_nonneg ‖wordBlock period 2 q v u‖)
      (Finset.mem_univ (fun i => w (natAdd 2 i)))
    nlinarith [norm_nonneg (word period (wordBlock period 2 q (fun i => w (natAdd 2 i)) u)
      (le_refl 2) (fun i => w (castAdd q i))),
      norm_nonneg (wordBlock period 2 q (fun i => w (natAdd 2 i)) u),
      sq_nonneg ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖]

end EulerSobolevTopBlocks
