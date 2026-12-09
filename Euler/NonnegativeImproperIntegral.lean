module

public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! Unbounded finite partial integrals of a nonnegative function force
its extended integral on the half-open interval to be infinite. Local
integrability is explicit, so no totalized real integral is used as a
substitute for an improper integral. -/

noncomputable section

namespace EulerNonnegativeImproperIntegral

open Set MeasureTheory
open scoped ENNReal

theorem lintegral_eq_top_of_unbounded_partials f T
    (hf : ∀ S, 0 < S → S < T → IntervalIntegrable f volume 0 S)
    (hnonneg : ∀ x ∈ Ico (0 : ℝ) T, 0 ≤ f x)
    (hunbounded : ∀ K, ∃ S, 0 < S ∧ S < T ∧
      K < ∫ x in (0 : ℝ)..S, f x) :
    (∫⁻ x in Ico (0 : ℝ) T, ENNReal.ofReal (f x))=⊤ := by
  by_contra hA
  obtain ⟨S,hS,hST,hK⟩ := hunbounded
    (∫⁻ x in Ico (0 : ℝ) T, ENNReal.ofReal (f x)).toReal
  exact (not_lt_of_ge ((fun f {S T : ℝ}
        (hS : 0 ≤ S) (hST : S < T) (hf : IntervalIntegrable f volume 0 S)
        (hnonneg : ∀ x ∈ Ioc (0 : ℝ) S, 0 ≤ f x) ↦ show ENNReal.ofReal (∫ x in (0 : ℝ)..S, f x) ≤
          ∫⁻ x in Ico (0 : ℝ) T, ENNReal.ofReal (f x) by
        rw [intervalIntegral.integral_of_le hS,
          ofReal_integral_eq_lintegral_ofReal hf.1
            (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)]
        exact lintegral_mono_set (fun _ hx => ⟨hx.1.le,hx.2.trans_lt hST⟩)) f hS.le hST (hf S hS hST)
      (fun x hx => hnonneg x ⟨hx.1.le,hx.2.trans_lt hST⟩))) ((ENNReal.lt_ofReal_iff_toReal_lt hA).2 hK)

end EulerNonnegativeImproperIntegral
