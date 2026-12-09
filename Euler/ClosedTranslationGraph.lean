module

public import Euler.EulerProof
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Filter

@[expose] public section

/-! Closed graphs of the genuine strong cylinder translation derivatives. -/

noncomputable section

namespace EulerClosedTranslationGraph

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderMollifier
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- A covering-space direction gives an additive one-parameter cylinder translation. -/
theorem translationPath_add a s t :
    translationPath period a (s + t) = translationPath period a s + translationPath period a t := by simp [translationPath, coveringMap, add_smul]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Strong differentiation of a translation orbit at zero determines its derivative everywhere. -/
theorem translation_hasDerivAt_all a f g
    (h : HasDerivAt (fun s => translation period (translationPath period a s) f) g 0) t :
    HasDerivAt (fun s => translation period (translationPath period a s) f)
      (translation period (translationPath period a t) g) t := by
  have hB : HasDerivAt
      (fun s => translation period (translationPath period a t)
        (translation period (translationPath period a s) f))
      (translation period (translationPath period a t) g) 0 :=
    (translation period (translationPath period a t)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have hA : (fun s => translation period (translationPath period a t)
      (translation period (translationPath period a (s - t)) f)) =
      fun s => translation period (translationPath period a s) f := by
    funext s
    rw [translation_add, ← translationPath_add]
    rw [show t + (s - t) = s by ring]
  simpa [Function.comp_def, id_eq, hA, one_smul] using (hB.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp))

/-- The graph of one genuine strong L² translation derivative, as a linear subspace. -/
def translationDerivativeGraph (a : LiftTangent) : Submodule ℝ (LiftL2 period × LiftL2 period) where
  carrier := {p | HasDerivAt (fun t => translation period (translationPath period a t) p.1) p.2 0}
  zero_mem' := by
    change HasDerivAt (fun t => translation period (translationPath period a t) 0) 0 0
    simpa [map_zero] using hasDerivAt_const (0 : ℝ) (0 : LiftL2 period)
  add_mem' := by
    intro p q hp hq
    change HasDerivAt (fun t => translation period (translationPath period a t) (p.1 + q.1)) (p.2 + q.2) 0
    simpa [map_add] using hp.fun_add hq
  smul_mem' := by
    intro r p hp
    change HasDerivAt (fun t => translation period (translationPath period a t) (r • p.1)) (r • p.2) 0
    simpa [map_smul, Pi.smul_def] using hp.const_smul r

/-- The strong translation derivative is a closed operator on the actual cylinder L² space. -/
theorem translationDerivativeGraph_closed a :
    IsClosed (translationDerivativeGraph period a : Set (LiftL2 period × LiftL2 period)) := by
  apply isSeqClosed_iff_isClosed.1
  intro v p hv hvp
  change HasDerivAt (fun t => translation period (translationPath period a t) p.1) p.2 0
  simpa [translationPath_zero, translation_zero] using (hasDerivAt_of_tendstoUniformly
       ((fun {ι : Type} {l : Filter ι}
      f g
      (hf : Tendsto f l (𝓝 g)) ↦ show TendstoUniformly (fun n t => translation period (translationPath period a t) (f n))
      (fun t => translation period (translationPath period a t) g) l by
           apply Metric.tendstoUniformly_iff.2
           intro ε hε
           filter_upwards [(hf.eventually (Metric.ball_mem_nhds g hε))] with n hn t
           rw [(translation period (translationPath period a t)).dist_map]
           simpa [dist_comm] using hn) (fun n => (v n).2) p.2 ((continuous_snd.tendsto p).comp hvp : Tendsto (fun n => (v n).2) atTop (𝓝 p.2))) (Eventually.of_forall (fun n t => translation_hasDerivAt_all period a (v n).1 (v n).2 (hv n) t) : ∀ᶠ n in atTop, ∀ t,
      HasDerivAt (fun s => translation period (translationPath period a s) (v n).1)
        (translation period (translationPath period a t) (v n).2) t)
       (fun t => (translation period (translationPath period a t)).continuous.continuousAt.tendsto.comp ((continuous_fst.tendsto p).comp hvp : Tendsto (fun n => (v n).1) atTop (𝓝 p.1))) 0)

end EulerClosedTranslationGraph
