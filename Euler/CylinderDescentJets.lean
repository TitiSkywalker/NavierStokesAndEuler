module

public import Euler.CylinderCoverDescent
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open AddSubgroup

@[expose] public section

/-! Descended cover tensors are the actual local spatial derivatives on
the cylinder. Their composition is the literal finite Taylor composition
used by the cylinder L² estimate. -/

noncomputable section

namespace EulerCylinderCoverDescent

open Set Function EulerLiftedGradientSpace EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (f : LiftTangent → W)
  (hperiod : ∀ (c : zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)

include hperiod in
omit [Fact (0 < P)] in
theorem iteratedFDeriv_deck n (c : zmultiples P) z :
    iteratedFDeriv ℝ n f (z.1,(c : ℝ)+z.2)=iteratedFDeriv ℝ n f z := by
  let a : LiftTangent := (0,(c : ℝ))
  have shift (w : LiftTangent) : w+a=(w.1,(c : ℝ)+w.2) := by
    apply Prod.ext <;> simp [a,add_comm]
  rw [← shift,← iteratedFDeriv_comp_add_right n a z,(show (fun w => f (w+a))=f by
      funext w
      rw [shift,hperiod])]

def jetSeries (q : LiftDomain P) : FormalMultilinearSeries ℝ LiftTangent W :=
  fun n => descend P (iteratedFDeriv ℝ n f) q

include hperiod in
theorem jetSeries_cover n z :
    jetSeries P f (coveringMap P z) n=iteratedFDeriv ℝ n f z :=
  descend_cover P _ (fiber_constant_of_deck P _ (iteratedFDeriv_deck P f hperiod n)) z

include hperiod in
omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem localFieldLift_descend_cover z :
    localFieldLift P (descend P f) (coveringMap P z)=fun h => f (z+h) := by
  rw [localFieldLift_cover,(show localFieldLift P (descend P f) 0=f by
      funext h
      change descend P f ((0 : Vector3)+h.1,(0 : AddCircle P)+(h.2 : AddCircle P))=f h
      rw [zero_add,zero_add]
      exact descend_cover P f (fiber_constant_of_deck P f hperiod) h)]

include hperiod in
theorem descend_smooth (hf : ContDiff ℝ ∞ f) q :
    ContDiff ℝ ∞ (localFieldLift P (descend P f) q) := by
  obtain ⟨z,rfl⟩ := (coveringMap_isOpenQuotient P).surjective q
  rw [localFieldLift_descend_cover P f hperiod]
  exact hf.comp (contDiff_const.add contDiff_id)

include hperiod in
theorem jetSeries_comp Φ
    (hf : ContDiff ℝ ∞ f) (hΦ : ContDiff ℝ ∞ Φ) q n :
    jetSeries P (f ∘ Φ) q n =
      (jetSeries P f (descendMap P Φ q)).taylorComp (jetSeries P Φ q) n := by
  rw [(show jetSeries P f (descendMap P Φ q) = ftaylorSeries ℝ f (Φ (sectionPoint P q)) by
      funext j
      exact jetSeries_cover P f hperiod j (Φ (sectionPoint P q)))]
  exact iteratedFDeriv_comp hf.contDiffAt hΦ.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)

include hperiod in
omit [Fact (0 < P)] [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem comp_deck (Φ : LiftTangent → LiftTangent)
    (hΦ : ∀ (c : zmultiples P) z,
      Φ (z.1,(c : ℝ)+z.2)=((Φ z).1,(c : ℝ)+(Φ z).2))
    (c : zmultiples P) z :
    (f ∘ Φ) (z.1,(c : ℝ)+z.2)=(f ∘ Φ) z := by grind [comp_def]

end EulerCylinderCoverDescent
