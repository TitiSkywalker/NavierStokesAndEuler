module

public import Euler.LpCylinderPaths
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Actual mixed translation orbits are smooth everywhere as soon as they are smooth at zero. -/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
@[simp] theorem pathTranslate_zero (f : C(K,CylinderL2 period V)) : pathTranslate period 0 f = f := by aesop

omit [CompactSpace K] in
/-- The true uniform-time mixed translations obey the group law. -/
theorem pathTranslate_add a b (f : C(K,CylinderL2 period V)) :
    pathTranslate period a (pathTranslate period b f) = pathTranslate period (a+b) f := by
  apply ContinuousMap.ext
  intro t
  exact translate_add period a b (f t)

/-- Local smoothness at zero propagates to the whole genuine mixed translation orbit. -/
theorem pathOrbit_contDiff_of_zero (f : C(K,CylinderL2 period V))
    (hzero : ContDiffAt ℝ ∞ (fun a => pathTranslate period a f) 0) :
    ContDiff ℝ ∞ (fun a => pathTranslate period a f) := by
  apply contDiff_iff_contDiffAt.2
  intro a
  have h := (pathTranslate (K := K) (V := V) period a).contDiff.contDiffAt.comp a (show ContDiffAt ℝ ∞ (fun b => pathTranslate period (b-a) f) a by
      exact ContDiffAt.comp (f := fun b => b-a) a (show ContDiffAt ℝ ∞ (fun b => pathTranslate period b f) (a-a) by simpa [sub_self] using hzero)
        (contDiffAt_id.sub contDiffAt_const))
  change ContDiffAt ℝ ∞ (fun b => pathTranslate period a (pathTranslate period (b-a) f)) a at h
  rwa [(show (fun b => pathTranslate period a (pathTranslate period (b-a) f)) =
      (fun b => pathTranslate period b f) by
      funext b
      simp only [pathTranslate_add]
      congr 1
      abel_nf)] at h

end EulerLpCylinderTranslation
