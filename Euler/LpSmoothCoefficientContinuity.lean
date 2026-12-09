module

public import Euler.LpSmoothCoefficientProduct
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Continuity of actual L² product jets

The ordinary derivative product rule reduces each spatial order to lower
orders with differentiated bounded coefficients. This proves continuity of
the genuine L² jets, including for operator-valued derivatives.
-/

noncomputable section

namespace EulerLpSmoothCoefficientProduct

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLpTranslation EulerLpTranslation.SmoothL2Field Filter
open scoped ContDiff BoundedContinuousFunction

universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jetLp_zero_from_value (f : SmoothL2Field V) :
    f.jetLp 0 =
      (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume f.toLp := by aesop

theorem jetLp_succ_from_derivative (f : SmoothL2Field V) n :
    f.jetLp (n+1) =
      (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (f.derivative.jetLp n) := by
  let L : (Space [×n]→L[ℝ] (Space →L[ℝ] V)) →L[ℝ] (Space [×(n+1)]→L[ℝ] V) :=
    (continuousMultilinearCurryRightEquiv' ℝ n Space V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [f.jetLp_ae (n+1),
    coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ)
      (E := Space [×n]→L[ℝ] (Space →L[ℝ] V)) (F := Space [×(n+1)]→L[ℝ] V)
      (σ := RingHom.id ℝ) L (f.derivative.jetLp n), f.derivative.jetLp_ae n] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, iteratedFDeriv_succ_eq_comp_right]
  rfl

theorem continuous_product_value (A : SmoothCoefficientPath K (V →L[ℝ] W))
    (f : K → SmoothL2Field V) (hf : Continuous (fun t => (f t).jetLp 0)) :
    Continuous (fun t => (product A t (f t)).toLp) := by
  rw [(funext (fun t => product_toLp A t (f t)) : (fun t => (product A t (f t)).toLp) =
      fun t => EulerLpOperatorField.full volume (A.field t) (f t).toLp)]
  apply ((EulerLpOperatorField.fullMap (E := V) (F := W) volume).continuous.comp A.field.continuous : Continuous (fun t => EulerLpOperatorField.full volume (A.field t))).clm_apply (continuous_toLp f hf)

/-- Every actual product jet is continuous in L², with no product-regularity hypothesis. -/
theorem continuous_product_jet (A : SmoothCoefficientPath K (V →L[ℝ] W))
    (f : K → SmoothL2Field V) (hf : ∀ n, Continuous (fun t => (f t).jetLp n)) n :
    Continuous (fun t => (product A t (f t)).jetLp n) := (show ∀ (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
   [NormedAddCommGroup W] [NormedSpace ℝ W]
   (A : SmoothCoefficientPath K (V →L[ℝ] W)) (f : K → SmoothL2Field V),
   (∀ k, Continuous (fun t => (f t).jetLp k)) →
   Continuous (fun t => (product A t (f t)).jetLp n) by
      induction n with
      | zero =>
        intro V W _ _ _ _ A f hf
        rw [(funext (fun t => jetLp_zero_from_value (product A t (f t))) : (fun t => (product A t (f t)).jetLp 0) =
            fun t => (continuousMultilinearCurryFin0 ℝ Space W).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
              2 volume (product A t (f t)).toLp)]
        exact ContinuousLinearMap.continuous _ |>.comp (continuous_product_value A f (hf 0))
      | succ n ih =>
        intro V W _ _ _ _ A f hf
        rw [(funext (fun t => jetLp_succ_from_derivative (product A t (f t)) n) : (fun t => (product A t (f t)).jetLp (n+1)) =
            fun t => (continuousMultilinearCurryRightEquiv' ℝ n Space W).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
              2 volume ((product A t (f t)).derivative.jetLp n))]
        exact ContinuousLinearMap.continuous _ |>.comp (show Continuous (fun t => (product A t (f t)).derivative.jetLp n) by
            rw [(funext (fun t => product_derivative_jetLp A t (f t) n) : (fun t => (product A t (f t)).derivative.jetLp n) =
                (fun t => (product (rightDerivative A) t (f t).derivative).jetLp n)+
                  (fun t => (product (leftDerivative A) t (f t)).jetLp n))]
            exact (ih (Space →L[ℝ] V) (Space →L[ℝ] W) (rightDerivative A)
                (fun t => (f t).derivative) (continuous_jetLp_derivative f hf)).add (ih V (Space →L[ℝ] W) (leftDerivative A) f hf))) V W A f hf

end EulerLpSmoothCoefficientProduct
