module

public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Real

@[expose] public section

/-!
# Scalar closure of the whole-space comparison estimate

The localized energy may have derivatives only in the interior of the time
interval. The integrating-factor argument below therefore uses continuity on
the closed interval and the mean-value theorem on its interior. In particular,
no energy inequality at a time endpoint is assumed.
-/


noncomputable section

open Set

namespace NavierStokesR3.ComparisonGronwall

/-- The weighted perturbed Gronwall estimate with a nonpositive initial value.
Only interior derivatives of `E` are needed. -/
theorem exp_neg_mul_le_of_deriv_le {T K ε} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 ≤ 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ K * E t + ε) :
    ∀ t ∈ Icc 0 T, exp (-K * t) * E t ≤ ε * t := by
  let G : ℝ → ℝ := fun t => exp (-K * t) * E t - ε * t
  let G' : ℝ → ℝ := fun t => exp (-K * t) * (E' t - K * E t) - ε
  intro t ht
  exact sub_nonpos.1 (((show AntitoneOn G (Icc 0 T) by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          hcont).sub (continuous_const.mul continuous_id).continuousOn : ContinuousOn G (Icc 0 T))
      · intro t ht
        exact ((fun t ht ↦ show HasDerivAt G (G' t) t by
            convert! ((((hasDerivAt_id t).const_mul (-K)).exp).mul (hderiv t ht)).sub ((hasDerivAt_id t).const_mul ε) using 1
            try dsimp [G]
            ring) t (by simpa [interior_Icc] using ht)).hasDerivWithinAt
      · intro t ht
        have ht' : t ∈ Ioo 0 T := by simpa [interior_Icc] using ht
        have hB : exp (-K * t) * (E' t - K * E t) ≤
            exp (-K * t) * ε :=
          mul_le_mul_of_nonneg_left (by linarith [hbound t ht']) (exp_pos _).le
        have hA : exp (-K * t) * ε ≤ ε := by
          simpa [one_mul] using mul_le_mul_of_nonneg_right (show exp (-K * t) ≤ 1 by
              rw [← exp_zero]
              exact exp_le_exp.2
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hK) ht'.1.le)) hε
        dsimp [G']
        linarith) ⟨le_rfl, hT⟩ ht ht.1).trans (show G 0 ≤ 0 by simpa [G] using hinitial))

/-- Perturbed Gronwall, retaining the actual time in the bound. -/
theorem le_exp_mul_of_deriv_le {T K ε} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 ≤ 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ K * E t + ε) :
    ∀ t ∈ Icc 0 T, E t ≤ ε * t * exp (K * t) := by
  intro t ht
  calc
    E t = exp (-K * t) * E t * exp (K * t) := by
      calc
        E t = E t * 1 := (mul_one _).symm
        _ = E t * (exp (-K * t) * exp (K * t)) := by rw [(show exp (-K * t) * exp (K * t) = 1 by
            rw [← exp_add]
            rw [(show -K * t + K * t = 0 by ring), exp_zero])]
        _ = _ := by ring
    _ ≤ ε * t * exp (K * t) := (mul_le_mul_of_nonneg_right (exp_neg_mul_le_of_deriv_le hT hK hε hcont hinitial hderiv hbound t ht) (exp_pos (K * t)).le)

/-- A forcing error of order `1 / R` gives a uniform energy error of the same
order. The numerator depends only on `C`, `K`, and the time interval. -/
theorem le_div_radius_of_deriv_le {T K C R} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C) (hR : 0 < R)
    (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ K * E t + C / R) :
    ∀ t ∈ Icc 0 T, E t ≤ (C * T * exp (K * T)) / R := by
  intro t ht
  convert! ((fun {T K ε : ℝ} {E E' : ℝ → ℝ}
        (hT : 0 ≤ T) (hK : 0 ≤ K) (hε : 0 ≤ ε)
        (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 ≤ 0)
        (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
        (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ K * E t + ε) ↦ show ∀ t ∈ Icc 0 T, E t ≤ ε * T * exp (K * T) by
        intro t ht
        calc
          E t ≤ ε * t * exp (K * t) :=
            le_exp_mul_of_deriv_le hT hK hε hcont hinitial hderiv hbound t ht
          _ ≤ ε * T * exp (K * T) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left ht.2 hε
            · exact exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK)
            · exact (exp_pos _).le
            · exact mul_nonneg hε hT) hT hK (div_nonneg hC hR.le)
      hcont hinitial.le hderiv hbound t ht) using 1
  ring

end NavierStokesR3.ComparisonGronwall
