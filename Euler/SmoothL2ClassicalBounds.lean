module

public import Euler.SmoothL2Gevrey
public import Euler.GevreyProductLp
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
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

/-! The classical label Sobolev norm also bounds the actual L² tensor
jets, so a parent satisfying (21) supplies every outer L² input needed
by the volume-preserving composition estimate. -/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory Filter Finset EulerSmoothLimit EulerMeanSmoothRepresentative
  EulerMeanClassicalWordBounds EulerParameterWordGevrey EulerPacketParentLabelBounds
  EulerGevreyProductLp
open scoped ContDiff

theorem hasJetBound_of_labelBound A K
    (h : HasLabelBound K A) : A.HasJetBound K K := by
  intro n
  exact ((fun (A : SmoothL2Field Space) (q n : ℕ) ↦ show ‖A.jetLp n‖ ≤ classicalBlockSize direction q A.toLp A.translation_contDiff n by
      apply ((show ‖A.jetLp n‖ ≤ wordSum direction (fun a => translation a A.toLp) n 0 by
          have ha (w : Fin n → Fin 3) :
              (ordinaryWord direction A.toLp w : Space → Space) =ᵐ[volume] wordDerivative direction A.field w := by
            simpa [(representative_unique A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae : representative A.toLp A.translation_contDiff = A.field)] using ordinaryWord_ae direction A.toLp A.translation_contDiff w
          let H : (Fin n → Fin 3) → Space → ℝ := fun w x => ‖wordDerivative direction A.field w x‖
          rw [norm_jetLp]
          simpa [(fun w ↦ show (eLpNorm (H w) 2 volume).toReal = ‖ordinaryWord direction A.toLp w‖ by
              rw [show H w = fun x => ‖wordDerivative direction A.field w x‖ from rfl,eLpNorm_norm]
              rw [← eLpNorm_congr_ae (ha w),Lp.norm_def]),wordSum,ordinaryWord,EulerMeanSolenoidal.translation,
            translation] using ((finite_domination volume (univ : Finset (Fin n → Fin 3)) (iteratedFDeriv ℝ n A.field)
                ((A.smooth.continuous_iteratedFDeriv (m := n) (by simp)).aestronglyMeasurable)
                H (fun w _ => ((fun w ↦ ((Lp.memLp (ordinaryWord direction A.toLp w)).ae_eq (ha w) : MemLp (wordDerivative direction A.field w) 2 volume)) w).norm) (tensor_le_wordSum A.field n ·)).2))).trans
      refine le_trans ?_ (le_of_eq
        (classicalBlockSize_eq direction q A.toLp A.translation_contDiff n).symm)
      unfold wordSum block
      exact sum_le_sum (fun w _ => norm_le_baseSize direction q _ 0)) A 6 n).trans
    ((h n).trans_eq (by rw [pow_succ]; ring))

theorem sup_bound_of_labelBound A K
    (h : HasLabelBound K A) n x :
    ‖iteratedFDeriv ℝ n A.field x‖ ≤ (embeddingCost*K)*K^n*(n.factorial : ℝ)^2 := by
  simpa [EulerGevrey.majorant,Nat.add_zero,mul_assoc] using (field_tensor_gevrey A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae
      6 (by norm_num) K K (source_block_bound A.toLp A.translation_contDiff K h) n x)

end EulerLpTranslation.SmoothL2Field
