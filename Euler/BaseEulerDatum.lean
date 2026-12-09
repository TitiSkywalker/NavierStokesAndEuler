module

public import Euler.GevreyCompactProduct
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.MeanSolenoidalSpace
public import Euler.PacketPotentialRegularity
open Metric

@[expose] public section

/-! The compact initial velocity in the manuscript is constructed using
the fixed factorial-bounded outer cutoff and the actual curl potential. -/

noncomputable section

namespace EulerBaseDatum

open Set Filter ContinuousLinearMap MeasureTheory EulerSmoothLimit EulerVectorCalculus
  EulerSpatialCutoffs EulerGevrey EulerGevreyFunctions EulerLpTranslation EulerMeanSolenoidal
open scoped ContDiff Topology

def potential (L : Space →L[ℝ] Space) (i : Fin 3) (x : Space) : ℝ :=
  outerCutoff x*linearPotential L i x

theorem potential_smooth L i :
    ContDiff ℝ ∞ (potential L i) :=
  outerCutoff_contDiff.mul (contDiff_linearPotential L i)

theorem potential_support L i :
    tsupport (potential L i) ⊆ closedBall (0 : Space) 2 :=
  tsupport_mul_subset_left.trans outerCutoff_support

def velocity (L : Space →L[ℝ] Space) : Space → Space := curl (potential L)

theorem velocity_smooth L : ContDiff ℝ ∞ (velocity L) :=
  contDiff_curl (potential L) (potential_smooth L)

theorem velocity_support L :
    tsupport (velocity L) ⊆ closedBall (0 : Space) 2 :=
  tsupport_curl_subset (potential L) _ isClosed_closedBall (potential_support L)

theorem velocity_compact L : HasCompactSupport (velocity L) :=
  (isCompact_closedBall (0 : Space) 2).of_isClosed_subset
    (isClosed_tsupport _) (velocity_support L)

theorem velocity_divergence L x :
    divergence (velocity L) x=0 := divergence_curl (potential L) (potential_smooth L) x

theorem velocity_odd L x : velocity L (-x)= -velocity L x := by
  apply odd_curl_of_even (potential L) (fun i => (potential_smooth L i).differentiable (by simp))
  intro i y
  simp [potential,outerCutoff_even,linearPotential_even]

theorem velocity_fderiv_plateau L
    (hL : LinearMap.trace ℝ Space L.toLinearMap=0) x (hx : ‖x‖ < 1) :
    fderiv ℝ (velocity L) x=L := by
  exact (show velocity L =ᶠ[𝓝 x] (L : Space → Space) by
      have hx' : x ∈ ball (0 : Space) 1 := by simpa [mem_ball,dist_zero_right] using hx
      filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
      exact (fun x hx ↦ show velocity L x=L x by
          exact (curl_congr_nhds _ _ x (fun i ↦ show potential L i =ᶠ[𝓝 x] linearPotential L i by
              filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : Space) 1 by simpa [mem_ball,dist_zero_right] using hx)] with y hy
              simp [potential,outerCutoff_one y ((by simpa [mem_ball,dist_zero_right] using hy : ‖y‖ < 1).le : ‖y‖ ≤ 1),one_mul])).trans (curl_linearPotential_of_trace_zero L hL x)) y (by simpa [mem_ball,dist_zero_right] using hy)).fderiv_eq.trans L.fderiv

def field (L : Space →L[ℝ] Space) : SmoothL2Field Space where
  field := velocity L
  smooth := velocity_smooth L
  integrable n := ((velocity_smooth L).continuous_iteratedFDeriv (m := n) (by simp)).memLp_of_hasCompactSupport
    ((velocity_compact L).iteratedFDeriv n)

def linear (β : ℝ) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1)

@[simp] theorem linear_apply β x :
    linear β x=x 1 • (EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1) := rfl

theorem linear_trace β : LinearMap.trace ℝ Space (linear β).toLinearMap=0 := by simp [← coordinateTrace_eq_linearTrace, coordinateTrace, Fin.sum_univ_three, linear_apply, PiLp.smul_apply]

theorem linear_norm β : ‖linear β‖ ≤ 1+|β| := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [linear_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (PiLp.norm_apply_le x 1) (show ‖(EuclideanSpace.single 0 1 : Space)+β • EuclideanSpace.single 2 1‖ ≤ 1+|β| by
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs]
      simp) (norm_nonneg _) (norm_nonneg x)).trans_eq (mul_comm _ _)

theorem linear_q β :
    linear β (EuclideanSpace.single 1 1)=EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1 := by
  simp [linear_apply]

end EulerBaseDatum
