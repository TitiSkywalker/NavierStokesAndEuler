module
import Euler.CylinderSobolevSpace
public import Euler.SmoothCoefficientPath
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Tactic.ReduceModChar
import Euler.MeanCoefficientPath
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Bounded linear images of genuine uniformly smooth coefficient paths. -/

noncomputable section

namespace EulerMeanCoefficients.SmoothCoefficientPath

open ContinuousLinearMap EulerSmoothLimit
open scoped BoundedContinuousFunction ContDiff

variable {K V W : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Apply a fixed bounded linear map to the actual field and all its literal derivative jets. -/
def map (L : V →L[ℝ] W) (A : SmoothCoefficientPath K V) : SmoothCoefficientPath K W where
  field := mapCoefficientPath L A.field
  smooth t := L.contDiff.comp (A.smooth t)
  jet n := mapCoefficientPath (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => Space) V W L) (A.jet n)
  jet_eq n t x := by
    change L.compContinuousMultilinearMap (A.jet n t x) =
      iteratedFDeriv ℝ n (fun y : Space => L (A.field t y)) x
    rw [A.jet_eq]
    exact (L.iteratedFDeriv_comp_left ((A.smooth t).contDiffAt (x := x)) (i := n) (by simp)).symm

@[simp] theorem map_apply (L : V →L[ℝ] W) (A : SmoothCoefficientPath K V) (t : K) (x : Space) :
    (map L A).field t x = L (A.field t x) := rfl

/-- Contraction of coefficient values preserves every actual spatial derivative bound. -/
theorem map_derivative_bound (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (A : SmoothCoefficientPath K V)
    (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C) (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n ((map L A).field t : Space → W) x‖ ≤ C := by
  have h := L.norm_iteratedFDeriv_comp_left ((A.smooth t).contDiffAt (x := x)) (n := n) (by simp)
  exact h.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by simpa only [one_mul] using hb t x))

end EulerMeanCoefficients.SmoothCoefficientPath
