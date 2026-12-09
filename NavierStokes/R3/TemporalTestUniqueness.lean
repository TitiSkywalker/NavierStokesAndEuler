module

public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! # Pointwise recovery from compact temporal tests -/


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.TemporalTestUniqueness
open scoped Topology ContDiff

theorem eq_zero_on_Ioo_of_setIntegral_tests {T} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioo (0 : ℝ) T))
    (htest : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      tsupport a ⊆ Ioo (0 : ℝ) T →
      (∫ t in Icc (0 : ℝ) T, a t • f t) = 0) :
    ∀ t ∈ Ioo (0 : ℝ) T, f t = 0 := by
  apply (fun {U : Set ℝ} hU {f : ℝ → ℂ}
      (hf : ContinuousOn f U)
      htest ↦ show ∀ t ∈ U, f t = 0 by
      exact Measure.eqOn_open_of_ae_eq (show f =ᵐ[volume.restrict U] (fun _ => (0 : ℂ)) by
          filter_upwards [ae_restrict_of_ae (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
              (hf.locallyIntegrableOn hU.measurableSet) htest), ae_restrict_mem hU.measurableSet] with t ht htU
          exact ht htU) hU hf continuousOn_const) isOpen_Ioo hf
  intro a ha hc hs
  rw [(fun {T : ℝ} {a : ℝ → ℝ} {f : ℝ → ℂ}
      (hs : tsupport a ⊆ Ioo (0 : ℝ) T) ↦ show (∫ t, a t • f t) = ∫ t in Icc (0 : ℝ) T, a t • f t by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      simp [(image_eq_zero_of_notMem_tsupport fun h =>
          ht (Ioo_subset_Icc_self (hs h)) : a t = 0), zero_smul]) hs]
  exact htest a ha hc hs

end NavierStokesR3.TemporalTestUniqueness
