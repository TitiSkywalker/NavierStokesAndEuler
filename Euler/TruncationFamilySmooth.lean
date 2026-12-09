module

public import Euler.FiniteEnergyTruncation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real

@[expose] public section

/-!
# Time dependence of the radial truncation

The radial average and potential truncation preserve joint smoothness.
For a velocity smooth only on nonnegative times, the square-time pullback
is globally smooth. Pulling this family back along the continuous square
root recovers the original truncation, which is sufficient for the
continuous-in-time spatial-jet interface of `SmoothTimeField`.
-/

noncomputable section


open Set MeasureTheory Filter EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff Topology

namespace Euler.ComparatorBridge
open scoped ContDiff Topology

/-- Spatial derivatives of a smooth joint family are jointly smooth. -/
theorem spatial_fderiv_family_smooth {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space × ℝ → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun xt : Space × ℝ => fderiv ℝ (fun y => f (y, xt.2)) xt.1) := by
  rw [(funext (fun xt ↦ show fderiv ℝ (fun y => f (y, xt.2)) xt.1 =
      (fderiv ℝ f xt).comp (ContinuousLinearMap.inl ℝ Space ℝ) by
          exact (((hf.differentiable (by simp)) xt).hasFDerivAt.comp xt.1
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) xt.1 xt.2)).fderiv) : (fun xt => fderiv ℝ (fun y => f (y, xt.2)) xt.1) =
      (fun xt => (fderiv ℝ f xt).comp (ContinuousLinearMap.inl ℝ Space ℝ)))]
  exact ((hf.fderiv_right (m := ∞) (by simp)).clm_comp
      (contDiff_const (c := ContinuousLinearMap.inl ℝ Space ℝ)))

/-- A fixed smooth cutoff gives a jointly smooth family of solenoidal truncations. -/
theorem potentialTruncation_family_smooth v
    (hv : ContDiff ℝ ∞ v) χ (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun xt : Space × ℝ => potentialTruncation (fun y => v (y, xt.2)) χ xt.1) := by
  apply (fun ψ
      (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) ↦ show ContDiff ℝ ∞ (fun xt : Space × ℝ => curl (fun i y => ψ i (y, xt.2)) xt.1) by
      apply (contDiff_piLp 2).2
      intro i
      exact ((spatial_fderiv_family_smooth (ψ (i + 2)) (hψ _)).clm_apply
        (contDiff_const (c := EuclideanSpace.single (i + 1) (1 : ℝ)))).sub
        ((spatial_fderiv_family_smooth (ψ (i + 1)) (hψ _)).clm_apply
          (contDiff_const (c := EuclideanSpace.single (i + 2) (1 : ℝ))))) (fun i xt => χ xt.1 * radialPotential (fun y => v (y, xt.2)) i xt.1)
  intro i
  exact (hχ.comp contDiff_fst).mul ((fun v
      (hv : ContDiff ℝ ∞ v) i ↦ show ContDiff ℝ ∞ (fun xt : Space × ℝ => radialPotential (fun y => v (y, xt.2)) i xt.1) by
      have hc (j : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x j) :=
        (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
      have hb := (show ContDiff ℝ ∞ (fun xt : Space × ℝ => radialAverage (fun y => v (y, xt.2)) xt.1) by
          let F : (Space × ℝ) × ℝ → Space := fun p => p.2 • v (p.2 • p.1.1, p.1.2)
          exact EulerCompactParameterIntegral.integral_contDiff 0 1 (by norm_num) F (show ContDiff ℝ ∞ F by
              exact contDiff_snd.smul (hv.comp
                ((contDiff_snd.smul contDiff_fst.fst).prodMk contDiff_fst.snd))))
      exact ((hc _).comp contDiff_fst |>.mul ((hc _).comp hb)).sub
        ((hc _).comp contDiff_fst |>.mul ((hc _).comp hb))) v hv i)

/-- Squaring the time parameter turns smoothness on the closed half-space into
global smoothness, including at time zero. -/
theorem nonnegative_time_square_smooth {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Space × ℝ → E) (hv : ContDiffOn ℝ ∞ v (univ ×ˢ Ici 0)) :
    ContDiff ℝ ∞ (fun xt : Space × ℝ => v (xt.1, xt.2 ^ 2)) := by
  apply contDiffOn_univ.1
  apply hv.comp (contDiff_fst.prodMk (contDiff_snd.pow 2)).contDiffOn
  intro xt _
  exact ⟨mem_univ _, show 0 ≤ xt.2 ^ 2 from sq_nonneg _⟩

/-- The radial truncation of a Comparator-smooth field has a globally smooth
square-time parametrization. -/
theorem potentialTruncation_square_family_smooth v
    (hv : ContDiffOn ℝ ∞ v (univ ×ˢ Ici 0))
    χ (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun xt : Space × ℝ =>
      potentialTruncation (fun y => v (y, xt.2 ^ 2)) χ xt.1) :=
  potentialTruncation_family_smooth _ (nonnegative_time_square_smooth v hv) χ hχ

/-- The continuous time map used to recover the original compact time interval. -/
def sqrtTimeMap (T : ℝ) : C(Icc (0 : ℝ) T, Icc (0 : ℝ) (sqrt T)) where
  toFun t := ⟨sqrt t, sqrt_nonneg _, sqrt_le_sqrt t.property.2⟩
  continuous_toFun := (continuous_sqrt.comp continuous_subtype_val).subtype_mk _

@[simp] theorem sqrtTimeMap_apply T t :
    (sqrtTimeMap T t : ℝ) = sqrt t := rfl

end Euler.ComparatorBridge
