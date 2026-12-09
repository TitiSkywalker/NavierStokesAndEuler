module

public import Euler.ProjectedEulerPairing
public import Euler.CompactSolenoidalDensity
public import Euler.CompactProjectedPairing
public import Euler.NonnegativeLogConvex
public import Euler.OrdinaryEulerStability
public import Euler.OrdinaryQuadraticStability
public import Euler.OrdinarySobolevTower
public import Euler.OrdinaryTransportCancellation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# The Comparator solution satisfies the weak projected Euler equation

The test family is the dense family of compact smooth solenoidal fields.
Only pointwise identification of the supplied smooth `L²` fields with the
Comparator velocity is assumed; no time regularity of those fields is used.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerOrdinarySobolev
open scoped ContDiff Topology

namespace Euler.ComparatorBridge
open scoped ContDiff Topology

/-- The exact weak projected derivative on the dense compact solenoidal
test family. This is derived from the Comparator Euler equation itself. -/
theorem comparator_projected_pairing_hasDerivAt
    {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessR3 u₀ v p) {T : ℝ} (hT : 0 < T)
    (A : Icc (0 : ℝ) T → SmoothL2Field Space)
    (hA : ∀ s, (A s).field = (v · s))
    g (hg : g ∈ compactSolenoidalTests)
    t (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => inner ℝ (g : L2) (A (projIcc 0 T hT.le r)).toLp)
      (inner ℝ (g : L2) (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp) t := by
  obtain ⟨φ, hφ, hφc, hφdiv, hB⟩ := compactSolenoidalTests_representation g hg
  exact (fun {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
      h {T : ℝ} (hT : 0 < T)
      (A : Icc (0 : ℝ) T → SmoothL2Field Space)
      (hA : ∀ s, (A s).field = (v · s))
      (g : solenoidalSpace) φ
      (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφdiv : ∀ x, EulerSmoothLimit.divergence φ x = 0)
      (hg : ((g : L2) : Space → Space) =ᵐ[volume] φ)
      t (ht : t ∈ Ioo 0 T) ↦ show HasDerivAt (fun r => inner ℝ (g : L2) (A (projIcc 0 T hT.le r)).toLp)
        (inner ℝ (g : L2) (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp) t by
      have hd := comparator_clamped_compact_pairing_hasDerivAt h hT A hA
        (g : L2) φ hφ hφc hφdiv hg t ht
      rwa [(show -(∫ x, inner ℝ (φ x) (fderiv ℝ (v · t) x (v x t))) =
          inner ℝ (g : L2) (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp by
          rw [EulerCompactProjectedPairing.inner_projectedRhs _ g.property,
            (fun (g : L2) φ (hg : (g : Space → Space) =ᵐ[volume] φ)
            (A : SmoothL2Field Space) ↦ show inner ℝ g A.toLp = ∫ x, inner ℝ (φ x) (A.field x) by
                rw [L2.inner_def]
                apply integral_congr_ae
                filter_upwards [hg, A.toLp_ae] with x hgx hAx
                rw [hgx, hAx]) _ φ hg]
          simp [advectionField_field, hA])] at hd) h hT A hA g φ
    hφ hφc hφdiv hB t ht

end Euler.ComparatorBridge
