module

public import Euler.OrdinaryEulerRestriction
public import Euler.OrdinaryEulerCauchy
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! A common short interval for an Euler family with Cauchy initial H3
data. A fixed tail member supplies the reference solution; the actual
stability theorem supplies the uniform H3 bound needed by the limit. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter Real MeasureTheory Finset EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
open scoped Topology

theorem tensorNorm_le_sub_add A B s :
    tensorNorm s A ≤ tensorNorm s (fieldSub A B)+tensorNorm s B := by
  unfold tensorNorm
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [jetLp_fieldSub]
  simpa [sub_add_cancel] using (norm_add_le (A.jetLp n-B.jetLp n) (B.jetLp n))

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

end Evolution

theorem exists_local_evolution_of_cauchy {T} {hT}
    (V : ℕ → Evolution T hT) (hpos : 0 < T)
    (hCauchy : ∀ ε, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      tensorNorm 3 (fieldSub ((V i).velocity ⟨0,le_rfl,hT⟩) ((V j).velocity ⟨0,le_rfl,hT⟩)) ≤ ε)
    (hinit : ∀ q, ∃ R, ∀ n, tensorNorm q ((V n).velocity ⟨0,le_rfl,hT⟩) ≤ R)
    (u0 : L2) (hu0 : Tendsto (fun n => ((V n).velocity ⟨0,le_rfl,hT⟩).toLp) atTop (𝓝 u0)) :
    ∃ L : ℝ, ∃ hL : 0 < L, L ≤ T ∧
      ∃ E : Evolution L hL.le, (E.velocity ⟨0,le_rfl,hL.le⟩).toLp=u0 := by
  obtain ⟨L,hL,hLT,N,M,hM⟩ := (show ∃ L, ∃ hL : 0 < L, ∃ hLT, ∃ N, ∃ M,
   ∀ n t, tensorNorm 3 (((V (n+N)).restrictTime L hL.le hLT).velocity t) ≤ M by
      obtain ⟨N,hN⟩ := hCauchy (1/2560) (by norm_num)
      let U := V N
      let C := stabilityConstant U.referenceSize
      have hC : 0 < C := stabilityConstant_pos U.referenceSize_nonneg
      let L := min T (log 2/(3*C))
      have hL : 0 < L := lt_min hpos (div_pos (log_pos (by norm_num) : 0 < log 2) (by positivity))
      have hLT : L ≤ T := min_le_left _ _
      have hA : 640*(1/2560 : ℝ)*exp (3*C*L) ≤ 1/2 := by linarith only [(show exp (3*C*L) ≤ 2 by
          have h := exp_le_exp.2 (show 3*C*L ≤ log 2 by
              have h := (le_div_iff₀ (show 0 < 3*C by positivity)).1 (min_le_right T (log 2/(3*C)))
              linarith only [h])
          rwa [exp_log (by norm_num : (0 : ℝ) < 2)] at h)]
      let R := U.restrictTime L hL.le hLT
      refine ⟨L,hL,hLT,N,1/2+40*U.referenceSize,?_⟩
      intro n t
      let W := (V (n+N)).restrictTime L hL.le hLT
      exact (tensorNorm_le_sub_add (W.velocity t) (R.velocity t) 3).trans (add_le_add ((R.h3_stability W U.referenceSize (1/2560)
          (U.restrictTime_referenceWordBound L hL.le hLT) (by norm_num) (hN (n+N) (by omega) N le_rfl : tensorNorm 3 (R.difference W ⟨0,le_rfl,hL.le⟩) ≤ 1/2560) hA t).trans hA : tensorNorm 3 (R.difference W t) ≤ 1/2) (tensorNorm_three_le _ _ (wordBound_mono (U.restrictTime_referenceWordBound L hL.le hLT t) (by omega)) : tensorNorm 3 (R.velocity t) ≤ 40*U.referenceSize)))
  let W := fun n => (V (n+N)).restrictTime L hL.le hLT
  have hb : ∀ q, ∃ R, ∀ n, tensorNorm q ((W n).velocity ⟨0,le_rfl,hL.le⟩) ≤ R := by
    intro q
    obtain ⟨R,hR⟩ := hinit q
    exact ⟨R,fun n => hR (n+N)⟩
  have hc : Tendsto (fun n => ((W n).velocity ⟨0,le_rfl,hL.le⟩).toLp) atTop (𝓝 u0) := hu0.comp (tendsto_add_atTop_nat N)
  refine ⟨L,hL,hLT,limitEvolutionOfH3 W hL M hM hb hc.cauchySeq,?_⟩
  exact limitEvolutionOfH3_initial W hL M hM hb hc.cauchySeq u0 hc

end EulerOrdinarySobolev
