module

public import Euler.CylinderSmoothOrbit
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import Euler.LpCylinderPaths

@[expose] public section

/-! The actual smooth representative retains the proved compact spatial support of its L² class. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerMetricTransport
  EulerLpSupportedSubspace EulerLpCylinderTranslation EulerLpCylinderPaths

variable (period : ℝ) [Fact (0 < period)]

/-- Vanishing outside a closed support region passes from the actual L² class to its smooth representative. -/
theorem representative_zero_outside S hS (hSc : IsClosed S)
    u (hu : SmoothOrbit period u) (hs : u ∈ Supported period Space S hS)
    (x : LiftDomain period) (hx : x.1 ∉ S) : representative period u hu x = 0 := by
  have hA : IsClosed (spatialSet period S) := hSc.preimage continuous_fst
  exact Measure.eqOn_open_of_ae_eq (show (representative period u hu) =ᵐ[(liftMeasure period).restrict (spatialSet period S)ᶜ]
      (fun _ => 0) by
      apply (ae_restrict_iff' hA.measurableSet.compl).2
      filter_upwards [(mem_supportedSpace_ae _ _ _ u).1 hs,representative_ae period u hu] with y hy he hB
      exact he.symm.trans (hy hB)) hA.isOpen_compl
    (smoothField_continuous period _ (representative_smooth period u hu)).continuousOn
    continuous_const.continuousOn hx

/-- The actual topological support is contained in the same closed spatial support. -/
theorem representative_tsupport_subset S hS (hSc : IsClosed S)
    u (hu : SmoothOrbit period u) (hs : u ∈ Supported period Space S hS) :
    tsupport (representative period u hu) ⊆ spatialSet period S := by
  apply closure_minimal _ (hSc.preimage continuous_fst)
  intro x hx
  by_contra hA
  exact hx (representative_zero_outside period S hS hSc u hu hs x hA)

/-- Compact spatial support remains compact after adjoining the periodic angle. -/
theorem representative_hasCompactSupport S hS (hSc : IsCompact S)
    u (hu : SmoothOrbit period u) (hs : u ∈ Supported period Space S hS) :
    HasCompactSupport (representative period u hu) := by
  exact (show IsCompact (spatialSet period S) by
      rw [(show spatialSet period S = S ×ˢ (univ : Set (AddCircle period)) by
          ext x
          simp [spatialSet,mem_preimage,mem_prod,mem_univ,and_true])]
      exact hSc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _)
    (representative_tsupport_subset period S hS hSc.isClosed u hu hs)

end EulerCylinderSmoothOrbit
