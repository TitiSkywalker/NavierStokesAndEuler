module

public import Euler.LpCylinderPaths
public import Euler.ElapsedTimePathGluing
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Bounded spatial maps and mixed derivative words commute with the actual elapsed-time join. -/

noncomputable section

namespace EulerElapsedTimePathGluing

open Set ContinuousLinearMap EulerTimeIntervalGlue EulerPacketTimePathGluing
  EulerVolterraConvolution EulerParameterWordGevrey
open scoped ContDiff

attribute [local instance] compactInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
  (u : C(Icc (0 : ℝ) τ,E)) (v : C(Icc (0 : ℝ) (S-τ),E))
  (hm : u ⟨τ,hτ0,le_rfl⟩ = v ⟨0,le_rfl,sub_nonneg.2 hτS⟩)

theorem join_map (L : E →L[ℝ] F) :
    L.compLeftContinuous ℝ (Icc (0 : ℝ) S) (join S τ hτ0 hτS u v hm) =
      join S τ hτ0 hτS (L.compLeftContinuous ℝ (Icc (0 : ℝ) τ) u)
        (L.compLeftContinuous ℝ (Icc (0 : ℝ) (S-τ)) v) (congrArg L hm) := by
  apply ContinuousMap.ext
  intro t
  change L (if (t : ℝ) ≤ τ then u (projIcc 0 τ hτ0 t)
    else v (elapsedTime S τ (projIcc τ S hτS t))) =
      if (t : ℝ) ≤ τ then L (u (projIcc 0 τ hτ0 t))
        else L (v (elapsedTime S τ (projIcc τ S hτS t)))
  split <;> rfl

end EulerElapsedTimePathGluing

namespace EulerLpCylinderTranslation

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerElapsedTimePathGluing EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
  (u : C(Icc (0 : ℝ) τ,CylinderL2 P V)) (v : C(Icc (0 : ℝ) (S-τ),CylinderL2 P V))
  (hm : u ⟨τ,hτ0,le_rfl⟩ = v ⟨0,le_rfl,sub_nonneg.2 hτS⟩)

theorem join_translation a :
    pathTranslate P a (join S τ hτ0 hτS u v hm) =
      join S τ hτ0 hτS (pathTranslate P a u) (pathTranslate P a v)
        (congrArg (translate P a) hm) :=
  join_map S τ hτ0 hτS u v hm (translate P a).toContinuousLinearMap

variable (hu : ContDiff ℝ ∞ (pathTranslate P · u))
  (hv : ContDiff ℝ ∞ (pathTranslate P · v))

include hu hv in
theorem join_orbit_contDiff :
    ContDiff ℝ ∞ (pathTranslate P · (join S τ hτ0 hτS u v hm)) := by
  simp only [(funext (join_translation P S τ hτ0 hτS u v hm) : (pathTranslate P · (join S τ hτ0 hτS u v hm)) = fun a => join S τ hτ0 hτS (pathTranslate P a u) (pathTranslate P a v) (congrArg (translate P a) hm))]
  exact join_contDiff S τ hτ0 hτS (pathTranslate P · u) (pathTranslate P · v)
    hu hv (fun a => congrArg (translate P a) hm)

include hu hv in
theorem join_orbit_block {ι} [Fintype ι] (directions : ι → LiftTangent) q n a :
    block directions q (pathTranslate P · (join S τ hτ0 hτS u v hm)) n a ≤
      block directions q (pathTranslate P · u) n a+
        block directions q (pathTranslate P · v) n a := by
  simp only [(funext (join_translation P S τ hτ0 hτS u v hm) : (pathTranslate P · (join S τ hτ0 hτS u v hm)) = fun b => join S τ hτ0 hτS (pathTranslate P b u) (pathTranslate P b v) (congrArg (translate P b) hm))]
  exact join_block_bound S τ hτ0 hτS (pathTranslate P · u) (pathTranslate P · v)
    hu hv (fun b => congrArg (translate P b) hm) directions q n a

end EulerLpCylinderTranslation
