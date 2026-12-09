module

public import Euler.CylinderMeasureDescent
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
open AddSubgroup

@[expose] public section

/-! Canonical descent of periodic cover fields and deck-equivariant maps
to the cylinder, with genuine continuity, inverse and volume properties. -/

noncomputable section

namespace EulerCylinderCoverDescent

open Set Function MeasureTheory EulerLiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)]

def sectionPoint (q : LiftDomain P) : LiftTangent :=
  (q.1,(AddCircle.equivIoc P 0 q.2 : ℝ))

theorem coveringMap_sectionPoint q : coveringMap P (sectionPoint P q)=q := by simp [sectionPoint, coveringMap, AddCircle.coe_equivIoc]

theorem sectionPoint_measurable : Measurable (sectionPoint P) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc P 0).measurable).comp measurable_snd)

def descend {V : Type*} (f : LiftTangent → V) (q : LiftDomain P) : V := f (sectionPoint P q)

theorem descend_cover {V} (f : LiftTangent → V)
    (hf : ∀ a b, coveringMap P a=coveringMap P b → f a=f b) z :
    descend P f (coveringMap P z)=f z :=
  hf _ _ (coveringMap_sectionPoint P (coveringMap P z))

theorem descend_measurable {V} [MeasurableSpace V] (f : LiftTangent → V)
    (hf : Measurable f) : Measurable (descend P f) := hf.comp (sectionPoint_measurable P)

theorem descend_continuous {V} [TopologicalSpace V] (f : LiftTangent → V)
    (hf : Continuous f) (he : ∀ a b, coveringMap P a=coveringMap P b → f a=f b) :
    Continuous (descend P f) := by
  apply (coveringMap_isOpenQuotient P).isQuotientMap.continuous_iff.2
  rw [(funext (descend_cover P f he) : descend P f ∘ coveringMap P = f)]
  exact hf

omit [Fact (0 < P)] in
theorem fiber_constant_of_deck {V : Type*} (f : LiftTangent → V)
    (hf : ∀ (c : zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)
    a b (h : coveringMap P a=coveringMap P b) : f a=f b := by
  let c : zmultiples P := ⟨a.2-b.2,(QuotientAddGroup.eq_iff_sub_mem.1 (congrArg (fun q => q.2) h : (a.2 : AddCircle P)=(b.2 : AddCircle P)) : a.2-b.2 ∈ zmultiples P)⟩
  rw [← (show (b.1,(c : ℝ)+b.2)=a by
      apply Prod.ext
      · exact (congrArg (fun q => q.1) h : a.1=b.1).symm
      · exact sub_add_cancel a.2 b.2)]
  exact hf c b

def descendMap (f : LiftTangent → LiftTangent) : LiftDomain P → LiftDomain P :=
  descend P (coveringMap P ∘ f)

variable (f : LiftTangent → LiftTangent)
  (hdeck : ∀ (c : zmultiples P) z,
    f (z.1,(c : ℝ)+z.2)=((f z).1,(c : ℝ)+(f z).2))

include hdeck in
omit [Fact (0 < P)] in
theorem map_fiber_constant a b (h : coveringMap P a=coveringMap P b) :
    coveringMap P (f a)=coveringMap P (f b) := by
  apply fiber_constant_of_deck P (coveringMap P ∘ f) _ a b h
  intro c z
  change coveringMap P (f (z.1,(c : ℝ)+z.2))=coveringMap P (f z)
  rw [hdeck]
  exact EulerCylinderMeasureDescent.coveringMap_deck P c (f z)

include hdeck in
theorem descendMap_cover z :
    descendMap P f (coveringMap P z)=coveringMap P (f z) :=
  descend_cover P (coveringMap P ∘ f) (map_fiber_constant P f hdeck) z

include hdeck in
theorem descendMap_measurePreserving (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (descendMap P f) (liftMeasure P) (liftMeasure P) :=
  EulerCylinderMeasureDescent.measurePreserving_of_cover P f (descendMap P f) hf
    (descend_measurable P _ ((coveringMap_isOpenQuotient P).continuous.measurable.comp hf.measurable))
    hdeck (fun z => (descendMap_cover P f hdeck z).symm)

end EulerCylinderCoverDescent
