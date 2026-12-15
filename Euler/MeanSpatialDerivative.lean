module
public import Euler.MeanSmoothRepresentative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Homotopy.Basic
import Euler.IsometricActionCalculus
import Euler.MeanOrdinaryLift
import Euler.MeanGradientTestSpace
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Strong ordinary L² spatial derivatives are the classical derivatives of the reconstructed field. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerVectorCalculus
  EulerMeanGradientTest
open scoped ContDiff

theorem representative_pointwise_translation_hasDerivAt (u : EulerMeanSolenoidal.L2)
    (hu : SmoothOrbit u) (v x : Space) :
    HasDerivAt (fun t : ℝ => representative u hu (x+t•v))
      (fderiv ℝ (representative u hu) x v) 0 := by
  have H := ((representative_smooth u hu).differentiable (by simp) x).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  simpa only [Function.comp_def] using H.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)

/-- No prior L² integrability of the classical derivative is assumed. -/
theorem orbitDerivative_ae_fderiv (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v : Space) :
    (orbitDerivative u v : Space → Space) =ᵐ[volume]
      fun x => fderiv ℝ (representative u hu) x v := by
  apply EulerStrongSmoothJet.lp_derivative_ae volume
    (fun t => EulerMeanSolenoidal.translation (t•v) u) (orbitDerivative u v)
    (fun t x => representative u hu (x+t•v))
    (fun x => fderiv ℝ (representative u hu) x v)
    _ (orbitDerivative_hasDerivAt u hu v) (representative_pointwise_translation_hasDerivAt u hu v)
  intro t
  filter_upwards [EulerMeanSolenoidal.translation_ae (t•v) u,
    (measurePreserving_add_right (volume : Measure Space) (t•v)).quasiMeasurePreserving.ae
      (representative_ae u hu)] with x h₁ h₂
  exact h₁.trans h₂

/-- The classical directional derivative is exactly the reconstructed strong derivative. -/
theorem fderiv_representative_apply (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v x : Space) :
    fderiv ℝ (representative u hu) x v =
      representative (orbitDerivative u v) (orbitDerivative_smooth u hu v) x := by
  have H := representative_unique (orbitDerivative u v) (orbitDerivative_smooth u hu v)
    (fun y => fderiv ℝ (representative u hu) y v)
    (((representative_smooth u hu).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
    (orbitDerivative_ae_fderiv u hu v)
  exact (congrFun H x).symm

end EulerMeanSmoothRepresentative
