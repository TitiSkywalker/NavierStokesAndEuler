module

public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Short-time confinement uses a velocity bound only inside the trapping ball. -/

noncomputable section

namespace EulerComparatorLocalFlow

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory cannot first leave the ball before the local speed budget is exhausted.
No bound on the velocity outside `‖x‖ ≤ B` is used. -/
theorem norm_lt_of_local_speed_bound X (V : ℝ → E → E)
    {δ A B M} (hM : 0 ≤ M) (hAB : A < B) (hsmall : δ * M < B - A)
    (hX : ContinuousOn X (Icc 0 δ))
    (hderiv : ∀ s ∈ Ioo 0 δ, HasDerivAt X (V s (X s)) s)
    (hinitial : ‖X 0‖ ≤ A)
    (hbound : ∀ s ∈ Icc 0 δ, ∀ x, ‖x‖ ≤ B → ‖V s x‖ ≤ M) :
    ∀ t ∈ Icc 0 δ, ‖X t‖ < B := by
  intro t ht
  by_contra hB
  let S : Set ℝ := {s ∈ Icc 0 δ | B ≤ ‖X s‖}
  obtain ⟨s, hs⟩ := (isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const hX.norm) (fun _ h => h.1) : IsCompact S).exists_isLeast (⟨t, ht, le_of_not_gt hB⟩ : S.Nonempty)
  have hsI : s ∈ Icc 0 δ := hs.1.1
  have hA : B ≤ ‖X s‖ := hs.1.2
  have hD : ‖X s‖ ≤ M * s + A := by
    calc
      ‖X s‖ = ‖(X s - X 0) + X 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖X s - X 0‖ + ‖X 0‖ := norm_add_le _ _
      _ ≤ M * s + A := add_le_add ((fun (X X' : ℝ → E) {T M : ℝ}
          (hT : 0 < T) (hM : 0 ≤ M) (hX : ContinuousOn X (Icc 0 T))
          (hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt X (X' s) s)
          (hbound : ∀ s ∈ Ioo 0 T, ‖X' s‖ ≤ M) ↦ show ‖X T - X 0‖ ≤ M * T by
            have hcl : closure (Ioo (0 : ℝ) T) = Icc 0 T := closure_Ioo hT.ne
            have h := lipschitzOnWith_iff_dist_le_mul.1 (show LipschitzOnWith ⟨M, hM⟩ X (Icc 0 T) by
                rw [← hcl]
                exact LipschitzOnWith.closure (by simpa [hcl] using hX) ((convex_Ioo (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
                    (fun s hs => (hderiv s hs).hasDerivWithinAt) (fun s hs => hbound s hs) : LipschitzOnWith ⟨M, hM⟩ X (Ioo 0 T)))
              T (right_mem_Icc.2 hT.le) 0 (left_mem_Icc.2 hT.le)
            change dist (X T) (X 0) ≤ M * dist T 0 at h
            simpa [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hT] using h) X (fun r => V r (X r)) (show 0 < s by
                exact lt_of_le_of_ne hsI.1 (show s ≠ 0 by
                    intro h
                    rw [h] at hA
                    exact (not_le_of_gt hAB) (hA.trans hinitial)).symm) hM
          (hX.mono (fun _ hr => ⟨hr.1, hr.2.trans hsI.2⟩))
          (fun r hr => hderiv r ⟨hr.1, hr.2.trans_le hsI.2⟩)
          (fun r hr => hbound r ⟨hr.1.le, hr.2.le.trans hsI.2⟩ (X r) ((show ∀ r ∈ Ioo 0 s, ‖X r‖ < B by
              intro r hr
              by_contra hn
              exact (not_le_of_gt hr.2) (hs.2 (⟨⟨hr.1.le, hr.2.le.trans hsI.2⟩, le_of_not_gt hn⟩ : r ∈ S))) r hr).le) : ‖X s - X 0‖ ≤ M * s) hinitial
  have hC : M * s ≤ M * δ := mul_le_mul_of_nonneg_left hsI.2 hM
  linarith

end EulerComparatorLocalFlow
