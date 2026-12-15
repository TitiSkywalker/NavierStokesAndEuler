module
public import Euler.CylinderMeasureDescent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Canonical descent of periodic cover fields and deck-equivariant maps
to the cylinder, with genuine continuity, inverse and volume properties. -/

noncomputable section

namespace EulerCylinderCoverDescent

open Set Function MeasureTheory EulerLiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)]

def sectionPoint (q : LiftDomain P) : LiftTangent :=
  (q.1,(AddCircle.equivIoc P 0 q.2 : ℝ))

theorem coveringMap_sectionPoint (q : LiftDomain P) : coveringMap P (sectionPoint P q)=q := by
  simp only [sectionPoint,coveringMap,AddCircle.coe_equivIoc]

theorem sectionPoint_measurable : Measurable (sectionPoint P) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc P 0).measurable).comp measurable_snd)

def descend {V : Type*} (f : LiftTangent → V) (q : LiftDomain P) : V := f (sectionPoint P q)

theorem descend_cover {V : Type*} (f : LiftTangent → V)
    (hf : ∀ a b, coveringMap P a=coveringMap P b → f a=f b) (z : LiftTangent) :
    descend P f (coveringMap P z)=f z :=
  hf _ _ (coveringMap_sectionPoint P (coveringMap P z))

theorem descend_measurable {V : Type*} [MeasurableSpace V] (f : LiftTangent → V)
    (hf : Measurable f) : Measurable (descend P f) := hf.comp (sectionPoint_measurable P)

theorem descend_continuous {V : Type*} [TopologicalSpace V] (f : LiftTangent → V)
    (hf : Continuous f) (he : ∀ a b, coveringMap P a=coveringMap P b → f a=f b) :
    Continuous (descend P f) := by
  apply (coveringMap_isOpenQuotient P).isQuotientMap.continuous_iff.mpr
  have h : descend P f ∘ coveringMap P = f := funext (descend_cover P f he)
  rw [h]
  exact hf

omit [Fact (0 < P)] in
theorem fiber_constant_of_deck {V : Type*} (f : LiftTangent → V)
    (hf : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)
    (a b : LiftTangent) (h : coveringMap P a=coveringMap P b) : f a=f b := by
  have h₁ : a.1=b.1 := congrArg (fun q : LiftDomain P => q.1) h
  have h₂ : (a.2 : AddCircle P)=(b.2 : AddCircle P) :=
    congrArg (fun q : LiftDomain P => q.2) h
  have hm : a.2-b.2 ∈ AddSubgroup.zmultiples P := QuotientAddGroup.eq_iff_sub_mem.mp h₂
  let c : AddSubgroup.zmultiples P := ⟨a.2-b.2,hm⟩
  have hz : (b.1,(c : ℝ)+b.2)=a := by
    apply Prod.ext
    · exact h₁.symm
    · exact sub_add_cancel a.2 b.2
  rw [← hz]
  exact hf c b

def descendMap (f : LiftTangent → LiftTangent) : LiftDomain P → LiftDomain P :=
  descend P (coveringMap P ∘ f)

variable (f : LiftTangent → LiftTangent)
  (hdeck : ∀ (c : AddSubgroup.zmultiples P) z,
    f (z.1,(c : ℝ)+z.2)=((f z).1,(c : ℝ)+(f z).2))

include hdeck in
omit [Fact (0 < P)] in
theorem map_fiber_constant (a b : LiftTangent) (h : coveringMap P a=coveringMap P b) :
    coveringMap P (f a)=coveringMap P (f b) := by
  apply fiber_constant_of_deck P (coveringMap P ∘ f) _ a b h
  intro c z
  change coveringMap P (f (z.1,(c : ℝ)+z.2))=coveringMap P (f z)
  rw [hdeck]
  exact EulerCylinderMeasureDescent.coveringMap_deck P c (f z)

include hdeck in
theorem descendMap_cover (z : LiftTangent) :
    descendMap P f (coveringMap P z)=coveringMap P (f z) :=
  descend_cover P (coveringMap P ∘ f) (map_fiber_constant P f hdeck) z

include hdeck in
theorem descendMap_measurePreserving (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (descendMap P f) (liftMeasure P) (liftMeasure P) :=
  EulerCylinderMeasureDescent.measurePreserving_of_cover P f (descendMap P f) hf
    (descend_measurable P _ ((coveringMap_isOpenQuotient P).continuous.measurable.comp hf.measurable))
    hdeck (fun z => (descendMap_cover P f hdeck z).symm)

end EulerCylinderCoverDescent
