module

public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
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
public import Init.TacticsExtra
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Upgrading an equation tested against a dense set

These Hilbert-space lemmas separate the time regularity argument from the PDE.
Uniform bounds for scalar derivatives against dense test vectors imply strong
Lipschitz continuity. Only scalar continuity is required at the time endpoints.
Likewise, an integral equation on dense tests determines the vector-valued
integral equation and hence its strong derivative when the right-hand side is
continuous.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology NNReal

namespace Euler.WeakHilbertODE
open scoped Topology NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A norm bound tested on a dense subset is a norm bound in the Hilbert space. -/
theorem norm_le_of_dense_inner_bound {D} (hD : Dense D)
    {z : H} {C} (hC : 0 ≤ C)
    (hbound : ∀ φ ∈ D, ‖inner ℝ φ z‖ ≤ C * ‖φ‖) : ‖z‖ ≤ C := by
  have hz := (show ∀ φ, ‖inner ℝ φ z‖ ≤ C * ‖φ‖ by
      intro φ
      exact hD.induction hbound
        (isClosed_le (continuous_id.inner continuous_const).norm
          (continuous_const.mul continuous_norm)) φ) z
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hz
  nlinarith [norm_nonneg z]

/-- A bounded vector right-hand side provides the scalar derivative bounds. -/
theorem lipschitzOnWith_of_dense_weak_equation
    {D} (hD : Dense D) {u b : ℝ → H} {a c} (hac : a < c)
    (C : ℝ≥0)
    (hcont : ∀ φ ∈ D, ContinuousOn (fun t => inner ℝ φ (u t)) (Icc a c))
    (hderiv : ∀ φ ∈ D, ∀ t ∈ Ioo a c,
      HasDerivAt (fun s => inner ℝ φ (u s)) (inner ℝ φ (b t)) t)
    (hbound : ∀ t ∈ Ioo a c, ‖b t‖ ≤ C) :
    LipschitzOnWith C u (Icc a c) := by
  apply (fun {D : Set H} hD {u : ℝ → H} {a c : ℝ} (hac : a < c)
      (C : ℝ≥0)
      (hcont : ∀ φ ∈ D, ContinuousOn (fun t => inner ℝ φ (u t)) (Icc a c))
      (hderiv : ∀ φ ∈ D, ∀ t ∈ Ioo a c,
        ∃ d : ℝ, HasDerivAt (fun s => inner ℝ φ (u s)) d t ∧
          ‖d‖ ≤ (C : ℝ) * ‖φ‖) ↦ show LipschitzOnWith C u (Icc a c) by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro t ht s hs
      apply norm_le_of_dense_inner_bound hD (mul_nonneg C.coe_nonneg (norm_nonneg _))
      intro φ hφ
      simpa [inner_sub_right, NNReal.coe_mul, coe_nnnorm, mul_right_comm] using ((lipschitzOnWith_iff_norm_sub_le.1 ((fun φ hφ ↦ show LipschitzOnWith (C * ‖φ‖₊) (fun t => inner ℝ φ (u t)) (Icc a c) by
          simpa [closure_Ioo hac.ne] using ((show LipschitzOnWith (C * ‖φ‖₊)
              (fun t => inner ℝ φ (u t)) (Ioo a c) by
              apply (convex_Ioo a c).lipschitzOnWith_of_nnnorm_deriv_le <;> intro t ht
              · exact (hderiv φ hφ t ht).choose_spec.1.differentiableAt
              · obtain ⟨d, hd, hdb⟩ := hderiv φ hφ t ht
                rw [hd.deriv]
                exact_mod_cast hdb).closure (by simpa [closure_Ioo hac.ne] using hcont φ hφ))) φ hφ)) ht hs)) hD hac C hcont
  intro φ hφ t ht
  refine ⟨inner ℝ φ (b t), hderiv φ hφ t ht, ?_⟩
  calc
    ‖inner ℝ φ (b t)‖ ≤ ‖φ‖ * ‖b t‖ := norm_inner_le_norm _ _
    _ ≤ ‖φ‖ * C := mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg _)
    _ = (C : ℝ) * ‖φ‖ := mul_comm _ _

variable [CompleteSpace H]

/-- Dense scalar integral identities imply the vector integral identity. -/
theorem sub_eq_integral_of_dense_pairing
    {D} (hD : Dense D) {u b : ℝ → H} {a t}
    (hb : IntervalIntegrable b volume a t)
    (hweak : ∀ φ ∈ D,
      inner ℝ φ (u t) - inner ℝ φ (u a) = ∫ s in a..t, inner ℝ φ (b s)) :
    u t - u a = ∫ s in a..t, b s := by
  apply (fun {D : Set H} hD {x y : H}
      (heq : ∀ φ ∈ D, inner ℝ φ x = inner ℝ φ y) ↦ show x = y by
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (norm_le_of_dense_inner_bound hD le_rfl (by
          intro φ hφ
          simp [inner_sub_right, heq φ hφ]) : ‖x - y‖ ≤ 0) (norm_nonneg _)))) hD
  intro φ hφ
  rw [inner_sub_right, hweak φ hφ]
  exact (innerSL ℝ φ).intervalIntegral_comp_comm hb

/-- Weak derivatives against a dense set and continuity of the vector
right-hand side imply the exact vector integral equation. -/
theorem sub_eq_integral_of_dense_weak_equation
    {D} (hD : Dense D) {u b : ℝ → H} {a c t}
    (hu : ∀ φ ∈ D, ContinuousOn (fun s => inner ℝ φ (u s)) (Icc a c))
    (hb : ContinuousOn b (Icc a c))
    (hderiv : ∀ φ ∈ D, ∀ s ∈ Ioo a c,
      HasDerivAt (fun r => inner ℝ φ (u r)) (inner ℝ φ (b s)) s)
    (ht : t ∈ Icc a c) : u t - u a = ∫ s in a..t, b s := by
  have hA : Icc a t ⊆ Icc a c := Icc_subset_Icc_right ht.2
  apply sub_eq_integral_of_dense_pairing hD
    ((hb.mono hA).intervalIntegrable_of_Icc ht.1)
  intro φ hφ
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hu φ hφ).mono hA)
  · intro s hs
    exact hderiv φ hφ s ⟨hs.1, hs.2.trans_le ht.2⟩
  · exact (continuousOn_const.inner (hb.mono hA)).intervalIntegrable_of_Icc ht.1

/-- A weak Hilbert-space ODE with a continuous right-hand side is a strong
ODE. It is enough to test on a dense set; the path need not be known to be
strongly continuous or strongly measurable beforehand. -/
theorem hasDerivWithinAt_of_dense_weak_equation
    {D} (hD : Dense D) {u b : ℝ → H} {a c t}
    (hu : ∀ φ ∈ D, ContinuousOn (fun s => inner ℝ φ (u s)) (Icc a c))
    (hb : ContinuousOn b (Icc a c))
    (hderiv : ∀ φ ∈ D, ∀ s ∈ Ioo a c,
      HasDerivAt (fun r => inner ℝ φ (u r)) (inner ℝ φ (b s)) s)
    (ht : t ∈ Icc a c) : HasDerivWithinAt u (b t) (Icc a c) t := by
  apply (fun {D : Set H} hD {u b : ℝ → H} {a c t : ℝ}
      (hb : ContinuousOn b (Icc a c)) (ht : t ∈ Icc a c)
      (hA : ∀ s ∈ Icc a c, ∀ φ ∈ D,
        inner ℝ φ (u s) - inner ℝ φ (u a) = ∫ r in a..s, inner ℝ φ (b r)) ↦ show HasDerivWithinAt u (b t) (Icc a c) t by
      have hbi : IntervalIntegrable b volume a c := hb.intervalIntegrable_of_Icc (ht.1.trans ht.2 : a ≤ c)
      let : Fact (t ∈ Icc a c) := ⟨ht⟩
      apply ((intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a c) (t := Icc a c)
          (hbi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)) : IntervalIntegrable b volume a t) (hb.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hb t ht) : HasDerivWithinAt (∫ r in a..·, b r)
          (b t) (Icc a c) t).const_add (u a)).congr_of_mem _ ht
      intro s hs
      exact (sub_eq_iff_eq_add.1 (sub_eq_integral_of_dense_pairing hD (hbi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs))) (hA s hs))).trans (add_comm _ _)) hD hb ht
  intro s hs φ _
  rw [← inner_sub_right, sub_eq_integral_of_dense_weak_equation hD hu hb hderiv hs]
  symm
  exact (innerSL ℝ φ).intervalIntegral_comp_comm
    ((hb.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)

/-- Interior-point form of the strong derivative supplied by the weak ODE. -/
theorem hasDerivAt_of_dense_weak_equation
    {D} (hD : Dense D) {u b : ℝ → H} {a c t}
    (hu : ∀ φ ∈ D, ContinuousOn (fun s => inner ℝ φ (u s)) (Icc a c))
    (hb : ContinuousOn b (Icc a c))
    (hderiv : ∀ φ ∈ D, ∀ s ∈ Ioo a c,
      HasDerivAt (fun r => inner ℝ φ (u r)) (inner ℝ φ (b s)) s)
    (ht : t ∈ Ioo a c) : HasDerivAt u (b t) t :=
  (hasDerivWithinAt_of_dense_weak_equation hD hu hb hderiv (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

end Euler.WeakHilbertODE
