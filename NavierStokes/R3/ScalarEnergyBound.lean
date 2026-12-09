module

public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Real

@[expose] public section

/-!
# A scalar bound for the forced energy inequality

The integrating factor controls an energy whose time derivative is bounded by
the energy plus a constant. Only derivatives in the interior of the time
interval are required.
-/


noncomputable section

open Set

namespace NavierStokesR3.ScalarEnergyBound

/-- The shifted energy has a nonincreasing integrating factor. -/
theorem forced_gronwall_weighted {T C} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ E t + C) :
    ∀ t ∈ Icc 0 T, (E t + C) * exp (-t) ≤ C := by
  let G : ℝ → ℝ := fun t => exp (-t) * (E t + C)
  let G' : ℝ → ℝ := fun t => exp (-t) * (E' t - (E t + C))
  intro t ht
  simpa [G, hinitial, mul_comm] using ((show AntitoneOn G (Icc 0 T) by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) ((continuous_exp.comp continuous_id.neg).continuousOn.mul
          (hcont.add continuousOn_const) : ContinuousOn G (Icc 0 T))
      · intro t ht
        exact ((fun t ht ↦ show HasDerivAt G (G' t) t by
            convert! ((hasDerivAt_id t).neg.exp).mul ((hderiv t ht).add_const C) using 1
            try dsimp [G]
            ring) t (by simpa [interior_Icc] using ht)).hasDerivWithinAt
      · intro t ht
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
          (sub_nonpos.2 (hbound t (by simpa [interior_Icc] using ht)))) ⟨le_rfl, hT⟩ ht ht.1)

/-- The scalar forced Gronwall estimate with zero initial energy. -/
theorem forced_gronwall {T C} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ E t + C) :
    ∀ t ∈ Icc 0 T, E t ≤ C * (exp t - 1) := by
  intro t ht
  have hA := mul_le_mul_of_nonneg_right (forced_gronwall_weighted hT hcont hinitial hderiv hbound t ht) (exp_pos t).le
  rw [mul_assoc, (show exp (-t) * exp t = 1 by
      rw [← exp_add]
      simp), mul_one] at hA
  calc
    E t ≤ C * exp t - C := by linarith
    _ = C * (exp t - 1) := by ring

/-- A bound independent of the endpoint of an interval contained in `[0, 1]`. -/
theorem forced_gronwall_uniform {T C} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hC : 0 ≤ C)
    (hcont : ContinuousOn E (Icc 0 T)) (hinitial : E 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ E t + C) :
    ∀ t ∈ Icc 0 T, E t ≤ C * exp 1 := by
  intro t ht
  calc
    E t ≤ C * (exp t - 1) :=
      forced_gronwall hT hcont hinitial hderiv hbound t ht
    _ ≤ C * exp t := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * exp 1 :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (ht.2.trans hT1)) hC

end NavierStokesR3.ScalarEnergyBound
