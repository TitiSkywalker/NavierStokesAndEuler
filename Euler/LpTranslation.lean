module
public import Euler.EulerProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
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
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Order.Monotone.Odd
import Mathlib.Tactic
import Euler.IsometricActionCalculus
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Genuine ordinary-space L² translations and closedness of their full derivative. -/

noncomputable section


namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev L2Space (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure Space)

def translation (a : Space) : L2Space V →ₗᵢ[ℝ] L2Space V :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Space => x+a) (measurePreserving_add_right volume a)

theorem translation_ae (a : Space) (u : L2Space V) :
    translation a u =ᵐ[volume] fun x => u (x+a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

@[simp] theorem translation_zero (u : L2Space V) : translation 0 u = u := by
  apply Lp.ext
  filter_upwards [translation_ae 0 u] with x hx
  simpa only [add_zero] using hx

theorem translation_add (a b : Space) (u : L2Space V) :
    translation a (translation b u) = translation (a+b) u := by
  apply Lp.ext
  filter_upwards [translation_ae a (translation b u),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae (translation_ae b u),
    translation_ae (a+b) u] with x ha hb hab
  rw [ha, hb, hab, add_assoc]

theorem translation_continuous (u : L2Space V) : Continuous (fun a : Space => translation a u) := by
  let g : Space → C(Space, Space) := fun a => ⟨fun x => x+a, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (fun a => measurePreserving_add_right (volume : Measure Space) a) (by norm_num)

theorem translation_hasFDerivAt_all (u : L2Space V) (D : Space →L[ℝ] L2Space V)
    (h : HasFDerivAt (fun a : Space => translation a u) D 0) (a : Space) :
    HasFDerivAt (fun b : Space => translation b u)
      ((translation a).toContinuousLinearMap.comp D) a :=
  EulerIsometricAction.hasFDerivAt_all translation translation_add u D h a

/-- Convergent ordinary L² fields and their actual translation derivatives have the expected derivative in the limit. -/
theorem translation_hasFDerivAt_limit (u : ℕ → L2Space V)
    (D : ℕ → Space →L[ℝ] L2Space V) (u₀ : L2Space V) (D₀ : Space →L[ℝ] L2Space V)
    (h : ∀ n, HasFDerivAt (fun a : Space => translation a (u n)) (D n) 0)
    (hu : Tendsto u atTop (𝓝 u₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    HasFDerivAt (fun a : Space => translation a u₀) D₀ 0 :=
  EulerIsometricAction.hasFDerivAt_limit translation translation_add translation_zero u D u₀ D₀ h hu hD

end EulerLpTranslation
