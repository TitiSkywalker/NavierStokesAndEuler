module

public import Euler.CylinderSobolevDerivatives
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Translation is strongly differentiable in the actual Sobolev topology with one more derivative. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Differentiating cylinder translation in Hq costs precisely one Sobolev derivative. -/
theorem sobolevTranslation_hasDerivAt {q} i u :
    HasDerivAt (fun t => sobolevTranslation period q (translationPath period (standardDirection i) t)
      (truncateOperator period q u)) (derivativeOperator period q i u) 0 := by
  let f : ℝ → SobolevSpace period q := fun t =>
    sobolevTranslation period q (translationPath period (standardDirection i) t) (truncateOperator period q u)
  let d : SobolevWord q → LiftL2 period := fun w =>
    u.val ⟨⟨w.1.val+1, Nat.succ_lt_succ w.1.isLt⟩, Fin.cons i w.2⟩
  have hd : HasDerivAt (fun t => (f t).val) d 0 := by
    apply hasDerivAt_pi.2
    intro w
    exact word_hasDerivAt period u w.1.isLt w.2 i
  let v : SobolevSpace period q := ⟨d, (show d ∈ sobolevSubspace period q by
      apply (sobolevSubspace period q).isClosed.mem_of_tendsto hd.tendsto_slope
      apply Filter.Eventually.of_forall
      intro t
      change (t-0)⁻¹ • ((f t).val - (f 0).val) ∈ sobolevSubspace period q
      exact (sobolevSubspace period q).smul_mem _ ((sobolevSubspace period q).sub_mem (f t).property (f 0).property))⟩
  have hv : HasDerivAt f v 0 := by
    apply hasDerivAt_iff_tendsto_slope.2
    rw [tendsto_subtype_rng]
    apply hd.tendsto_slope
  rw [(show v = derivativeOperator period q i u by
      apply value_injective period
      apply ((valueOperator period q).hasFDerivAt.comp_hasDerivAt 0 hv : HasDerivAt (fun t => value period (f t)) (value period v) 0).unique (derivativeOperator_hasDerivAt period i u))] at hv
  exact hv

end EulerCylinderSobolevSpace
