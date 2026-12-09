module

public import Euler.SmoothTimeSuperposition
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.FDeriv.Partial
open ContinuousLinearMap

@[expose] public section

/-! Actual time derivatives and the genuine spatial jets give joint C¹
regularity on the interior of the time interval. -/

noncomputable section


open scoped ContDiff Topology BoundedContinuousFunction

namespace SmoothTimeField
open scoped ContDiff Topology BoundedContinuousFunction

open Set Filter EulerVolterraConvolution

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V)

def realField (t : ℝ) (x : E) : V := extendPath T hT A.field t x

@[simp] theorem realField_apply (t : Icc (0 : ℝ) T) x :
    A.realField T hT t x = A.field t x := by
  simp [realField, extendPath, projIcc_of_mem hT t.property]

theorem realField_joint_continuous : Continuous (Function.uncurry (A.realField T hT)) := by
  have hc := extendPath_continuous T hT A.field
  change Continuous (fun p : ℝ × E => extendPath T hT A.field p.1 p.2)
  fun_prop

def TimeDerivative : Prop := ∀ t, ∀ x,
  HasDerivWithinAt (A.realField T hT · x) (A₁.field t x) (Icc (0 : ℝ) T) t

def jointDerivative (t : ℝ) (x : E) : (ℝ × E) →L[ℝ] V :=
  (toSpanSingleton ℝ (A₁.realField T hT t x)).coprod
    (A.derivative.realField T hT t x)

theorem jointDerivative_continuous :
    Continuous (Function.uncurry (jointDerivative T hT A A₁)) := ((ContinuousLinearMap.toSpanSingletonLIE ℝ V).continuous.comp
      (A₁.realField_joint_continuous T hT) : Continuous (fun p : ℝ × E =>
      ContinuousLinearMap.toSpanSingleton ℝ (A₁.realField T hT p.1 p.2))).continuousLinearMapCoprod (A.derivative.realField_joint_continuous T hT)

theorem realField_hasFDerivAt (htime : TimeDerivative T hT A A₁)
    t (ht : t ∈ Ioo 0 T) x :
    HasFDerivAt (Function.uncurry (A.realField T hT)) (jointDerivative T hT A A₁ t x) (t,x) := by
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod
    (f := A.realField T hT) (u := (t,x))
    (f₁ := fun s y => toSpanSingleton ℝ (A₁.realField T hT s y))
    (f₂ := A.derivative.realField T hT)
  · filter_upwards [((continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2) : ∀ᶠ p in 𝓝 (t,x), p.1 ∈ Ioo 0 T)] with p hp
    change HasFDerivAt (A.realField T hT · p.2)
      (toSpanSingleton ℝ (A₁.realField T hT p.1 p.2)) p.1
    simpa [realField, extendPath, projIcc_of_mem hT ⟨hp.1.le,hp.2.le⟩]
      using ((htime ⟨p.1,hp.1.le,hp.2.le⟩ p.2).hasDerivAt (Icc_mem_nhds hp.1 hp.2)).hasFDerivAt
  · apply Eventually.of_forall
    intro p
    change HasFDerivAt (A.field (projIcc 0 T hT p.1) : E → V)
      (A.derivativeField (projIcc 0 T hT p.1) p.2) p.2
    rw [A.derivativeField_eq]
    exact (((A.smooth (projIcc 0 T hT p.1)).differentiable (by simp) p.2).hasFDerivAt)
  · exact ((toSpanSingletonLIE ℝ V).continuous.comp
      (A₁.realField_joint_continuous T hT)).continuousAt
  · exact (A.derivative.realField_joint_continuous T hT).continuousAt

theorem realField_contDiffAt_one (htime : TimeDerivative T hT A A₁)
    t (ht : t ∈ Ioo 0 T) x :
    ContDiffAt ℝ 1 (Function.uncurry (A.realField T hT)) (t,x) := by
  rw [contDiffAt_one_iff]
  refine ⟨Function.uncurry (jointDerivative T hT A A₁),
    {p | p.1 ∈ Ioo 0 T}, ?_,
    (jointDerivative_continuous T hT A A₁).continuousOn, ?_⟩
  · exact (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  · intro p hp
    exact realField_hasFDerivAt T hT A A₁ htime p.1 hp p.2

end SmoothTimeField
