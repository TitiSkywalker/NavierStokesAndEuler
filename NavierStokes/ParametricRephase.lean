module

public import NavierStokes.SmoothParameterIntegral
public import NavierStokes.LoopMoments
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
open ContinuousLinearMap

@[expose] public section

/-!
# Jointly smooth rephasing by positive periodic densities

Each parameter supplies an actual `SmoothLoop.CircleDensity`. The inverse is
the globally defined monotone inverse already constructed there. Its joint
smoothness is proved with the inverse function theorem applied to the triangular
map `(p, θ) ↦ (p, Φ(p, θ))`; no smooth inverse is postulated.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

namespace NavierStokes.ParametricRephase
open scoped Topology ContDiff Interval

open SmoothLoop

variable {E : Type*}

def familyRate (d : E → CircleDensity) (z : E × ℝ) : ℝ := (d z.1).rate z.2

def familyPhase (d : E → CircleDensity) (z : E × ℝ) : ℝ := phaseMap (d z.1) z.2

def inversePhase (d : E → CircleDensity) (z : E × ℝ) : ℝ :=
  (phaseHomeomorph (d z.1)).symm z.2

def forwardMap (d : E → CircleDensity) (z : E × ℝ) : E × ℝ :=
  (z.1, familyPhase d z)

def inverseMap (d : E → CircleDensity) (z : E × ℝ) : E × ℝ :=
  (z.1, inversePhase d z)

theorem inverseMap_forwardMap d (z : E × ℝ) :
    inverseMap d (forwardMap d z) = z := by
  change (z.1, (phaseHomeomorph (d z.1)).symm (phaseHomeomorph (d z.1) z.2)) = z
  rw [(phaseHomeomorph (d z.1)).symm_apply_apply]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section InverseSmoothness

variable [CompleteSpace E]

end InverseSmoothness

variable {V : Type*}

def rephaseFamily (d : E → CircleDensity) (f : E × ℝ → V) (z : E × ℝ) : V :=
  f (inverseMap d z)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Genuine iterated derivatives in the parameter while the last variable is
held fixed. This is not a separately postulated family of jets. -/
def parameterJet (F : E × ℝ → V) (k : ℕ) (z : E × ℝ) : E [×k]→L[ℝ] V :=
  iteratedFDeriv ℝ k (fun p => F (p, z.2)) z.1

/-- Joint smoothness implies joint smoothness of every genuine parameter jet.
This supplies the derivative continuity used in compact-interval integration. -/
theorem parameterJet_contDiffOn (F : E × ℝ → V) U (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) k :
    ContDiffOn ℝ ∞ (parameterJet F k) (U ×ˢ univ) := by
  induction k with
  | zero =>
      exact hF.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 ℝ E V).symm : V →L[ℝ] E [×0]→L[ℝ] V)
  | succ k ih =>
      intro z hz
      exact ((((ih.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz) : ContDiffAt ℝ ∞ (parameterJet F k) z).comp (z, z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd) : ContDiffAt ℝ ∞
          (fun w => parameterJet F k (w.2, w.1.2)) (z, z.1)).fderiv contDiffAt_fst (by simp) : ContDiffAt ℝ ∞
          (fun w => fderiv ℝ (fun p => parameterJet F k (p, w.2)) w.1) z).continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm :
          (E →L[ℝ] E [×k]→L[ℝ] V) →L[ℝ] E [×(k + 1)]→L[ℝ] V)).contDiffWithinAt

/-- Integration over a fixed compact interval preserves joint smoothness.
All derivative domination is derived from compactness in the imported theorem. -/
theorem intervalIntegral_contDiffOn_of_joint [ProperSpace E] [CompleteSpace V]
    (F : E × ℝ → V) U (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) a b (hab : a ≤ b) :
    ContDiffOn ℝ ∞ (fun p => ∫ t in a..b, F (p, t)) U := by
  apply SmoothParameterIntegral.contDiffOn_intervalIntegral_of_continuous_jet hU hab
  · intro t _
    exact hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp => ⟨hp, mem_univ _⟩)
  · intro k
    change ContinuousOn (parameterJet F k) (U ×ˢ Icc a b)
    exact (parameterJet_contDiffOn F U hU hF k).continuousOn.mono
      (Set.prod_mono Subset.rfl (subset_univ _))

/-- Smooth loops remain jointly smooth under the constructed parameter-dependent
phase inverse. Their period becomes one by `rephaseFamily_periodic`. -/
theorem rephaseFamily_contDiffOn [FiniteDimensional ℝ E]
    d (f : E × ℝ → V) U (hU : IsOpen U)
    (hrate : ContDiffOn ℝ ∞ (familyRate d) (U ×ˢ univ))
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (rephaseFamily d f) (U ×ˢ univ) := by
  have familyPhase_contDiffOn [FiniteDimensional ℝ E]
   :
   ContDiffOn ℝ ∞ (familyPhase d) (U ×ˢ univ) := by
    let F : (E × ℝ) × ℝ → ℝ := fun z => familyRate d (z.1.1, z.1.2 * z.2)
    rw [(show familyPhase d = (fun z => z.2 * ∫ t in (0 : ℝ)..1, F (z, t)) by
        funext z
        exact (fun d z ↦ show familyPhase d z = z.2 * ∫ t in (0 : ℝ)..1, familyRate d (z.1, z.2 * t) by
            simpa [familyPhase, familyRate, phaseMap, smul_eq_mul, mul_zero, mul_one] using (intervalIntegral.smul_integral_comp_mul_left
                (fun t => familyRate d (z.1, t)) z.2 (a := 0) (b := 1)).symm) d z)]
    exact contDiff_snd.contDiffOn.mul (intervalIntegral_contDiffOn_of_joint F (U ×ˢ univ)
        (hU.prod isOpen_univ) (hrate.comp ((contDiff_fst.fst).prodMk ((contDiff_fst.snd).mul contDiff_snd)).contDiffOn
            (fun z hz => ⟨hz.1.1, mem_univ _⟩) : ContDiffOn ℝ ∞ F ((U ×ˢ univ) ×ˢ univ)) 0 1 (by norm_num))
  exact (fun [CompleteSpace E]
   hphase ↦ show ContDiffOn ℝ ∞ (rephaseFamily d f) (U ×ˢ univ) by
      exact hf.comp ((show ContDiffOn ℝ ∞ (inverseMap d) (U ×ˢ univ) by
          intro z hz
          apply ((fun d z
              hphase ↦ show ContDiffAt ℝ ∞ (inverseMap d) z by
              let a := inverseMap d z
              have hforward : ContDiffAt ℝ ∞ (forwardMap d) a :=
                contDiffAt_fst.prodMk hphase
              obtain ⟨L, hL⟩ := (fun z
               hphase ↦ show ∃ L : (E × ℝ) ≃L[ℝ] (E × ℝ), HasFDerivAt (forwardMap d) (L : (E × ℝ) →L[ℝ] (E × ℝ)) z by
                  let D : (E × ℝ) →L[ℝ] ℝ := fderiv ℝ (familyPhase d) z
                  let B : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
                    (Units.mk0 (familyRate d z) (ne_of_gt ((d z.1).positive z.2)))
                  let A : E →L[ℝ] ℝ := D.comp (inl ℝ E ℝ)
                  let L : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
                    (ContinuousLinearEquiv.refl ℝ E).skewProd B A
                  refine ⟨L, ?_⟩
                  rw [(show (L : (E × ℝ) →L[ℝ] (E × ℝ)) =
                      (fst ℝ E ℝ).prod D by
                      apply ContinuousLinearMap.ext
                      intro y
                      apply Prod.ext
                      · rfl
                      · change B y.2 + D (y.1, 0) = D y
                        have hv : D (0, y.2) = B y.2 := congrArg (fun f => f y.2) ((show HasFDerivAt (phaseMap (d z.1))
                            (D.comp (inr ℝ E ℝ)) z.2 by
                              change HasFDerivAt ((familyPhase d) ∘ fun t => (z.1, t))
                                (D.comp (inr ℝ E ℝ)) z.2
                              exact hphase.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).unique ((phaseMap_hasDerivAt (d z.1) z.2).hasFDerivAt_equiv
                              (ne_of_gt ((d z.1).positive z.2)) : HasFDerivAt (phaseMap (d z.1)) (B : ℝ →L[ℝ] ℝ) z.2) : D.comp (inr ℝ E ℝ) = (B : ℝ →L[ℝ] ℝ))
                        rw [← hv, ← map_add]
                        simp)]
                  apply hasFDerivAt_fst.prodMk hphase.hasFDerivAt) a (hphase.differentiableAt (by simp))
              have hone : (∞ : WithTop ℕ∞) ≠ 0 := by simp
              simpa [a, (fun d (z : E × ℝ) ↦ show forwardMap d (inverseMap d z) = z by
                  change (z.1, phaseHomeomorph (d z.1) ((phaseHomeomorph (d z.1)).symm z.2)) = z
                  rw [(phaseHomeomorph (d z.1)).apply_symm_apply])] using ((hforward.to_localInverse hL hone).congr_of_eventuallyEq ((hforward.hasStrictFDerivAt' hL hone).localInverse_unique (Eventually.of_forall (inverseMap_forwardMap d)) : inverseMap d =ᶠ[𝓝 (forwardMap d a)] hforward.localInverse hL hone) : ContDiffAt ℝ ∞ (inverseMap d) (forwardMap d a))) d z _).contDiffWithinAt
          apply hphase.contDiffAt
          exact (hU.prod isOpen_univ).mem_nhds ⟨hz.1, mem_univ _⟩))
        (fun z hz => ⟨hz.1, mem_univ _⟩)) (familyPhase_contDiffOn)

end NavierStokes.ParametricRephase
