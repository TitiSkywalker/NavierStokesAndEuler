module
public import Euler.EulerProof
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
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
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Order.Monotone.Odd
import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Genuine time derivatives of the inverse deformation and its transported normal. -/

noncomputable section

namespace EulerDeformationTime

open Set ContinuousLinearMap EulerSmoothLimit

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance

def inverseUnit (F G : Space →L[ℝ] Space)
    (hFG : F.comp G = ContinuousLinearMap.id ℝ Space)
    (hGF : G.comp F = ContinuousLinearMap.id ℝ Space) : (Space →L[ℝ] Space)ˣ where
  val := F
  inv := G
  val_inv := hFG
  inv_val := hGF

theorem inverse_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (ht : t ∈ s)
    (F G : ℝ → Space →L[ℝ] Space) (F₁ : Space →L[ℝ] Space)
    (hFG : ∀ r ∈ s, (F r).comp (G r) = ContinuousLinearMap.id ℝ Space)
    (hGF : ∀ r ∈ s, (G r).comp (F r) = ContinuousLinearMap.id ℝ Space)
    (hF : HasDerivWithinAt F F₁ s t) :
    HasDerivWithinAt G (-((G t).comp (F₁.comp (G t)))) s t := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ)
    (inverseUnit (F t) (G t) (hFG t ht) (hGF t ht))).comp_hasDerivWithinAt t hF
  change HasDerivWithinAt (fun r => Ring.inverse (F r)) (-((G t).comp (F₁.comp (G t)))) s t at h
  apply h.congr_of_mem _ ht
  intro r hr
  exact (Ring.inverse_unit (inverseUnit (F r) (G r) (hFG r hr) (hGF r hr))).symm

/-- F_t=MF implies (F⁻¹)_t=−F⁻¹M on the same closed time set. -/
theorem inverse_strain_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (ht : t ∈ s)
    (F G : ℝ → Space →L[ℝ] Space) (M : Space →L[ℝ] Space)
    (hFG : ∀ r ∈ s, (F r).comp (G r) = ContinuousLinearMap.id ℝ Space)
    (hGF : ∀ r ∈ s, (G r).comp (F r) = ContinuousLinearMap.id ℝ Space)
    (hF : HasDerivWithinAt F (M.comp (F t)) s t) :
    HasDerivWithinAt G (-((G t).comp M)) s t := by
  have h := inverse_hasDerivWithinAt s t ht F G (M.comp (F t)) hFG hGF hF
  rwa [ContinuousLinearMap.comp_assoc M (F t) (G t), hFG t ht, ContinuousLinearMap.comp_id] at h

end EulerDeformationTime
