module

public import Euler.CompactCurlBounds
public import Euler.OrdinaryEulerBKM
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! A classical comparison field with uniformly confined vorticity cannot
agree with the maximal ordinary solution throughout a finite lifespan.
The contradiction uses the proved Beale--Kato--Majda integral criterion. -/

noncomputable section

open Set EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerOrdinarySobolev EulerVectorCalculus EulerMeanBoundary EulerMeanCutoffCurl

namespace Euler.ComparatorBridge

variable {A : SmoothL2Field Space} (L : FiniteLifespan A)
  {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}

theorem finiteLifespan_contradiction_of_compact_vorticity
    (h : EulerExistenceAndSmoothnessR3 A.field v p)
    K (hK : IsCompact K)
    (hmatch : ∀ t, L.maximalVelocity t = (v · (t : ℝ)))
    (hsupport : ∀ (t : L.Time) x, x ∉ K →
      vectorCurl (L.maximalVelocity t) x = 0) : False := by
  obtain ⟨M, hM, hA⟩ := h.vorticity_bounded_on_compact K hK L.duration
  obtain ⟨S, hS, hSL, t, hB⟩ := L.vorticityIntegral_unbounded (M * L.duration)
  exact (not_lt_of_ge (((L.evolution S hS hSL).vorticityIntegral_le_const M (show ∀ s x, ‖vectorCurl ((L.evolution S hS hSL).velocity s).field x‖ ≤ M by
      intro s x
      rw [← L.maximalVelocity_eq_evolution S hS hSL s]
      exact (show ∀ (t : L.Time) x, ‖vectorCurl (L.maximalVelocity t) x‖ ≤ M by
          intro t x
          by_cases hx : x ∈ K
          · rw [hmatch t]
            exact hA t ⟨t.property.1, t.property.2.le⟩ x hx
          · rw [hsupport t x hx, norm_zero]
            exact hM) _ x) t).trans (mul_le_mul_of_nonneg_left (t.property.2.trans hSL.le : (t : ℝ) ≤ L.duration) hM))) hB

end Euler.ComparatorBridge
