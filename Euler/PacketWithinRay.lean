module
import Euler.ClosedIntervalDerivativeExtension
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

/-! Ray control for the genuine within-interval packet equations. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketPerturbation EulerClosedIntervalDerivativeExtension

theorem ray_closeness_within
    {β Θ T e : ℝ} {A : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 < T) (hT : T ≤ Θ)
    (he : 0 ≤ e) (hsmall : 400*e*Θ^5 ≤ 1)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (A t 0 0*P t+A t 0 1*Q t+A t 0 2*N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (A t 1 0*P t+A t 1 1*Q t+A t 1 2*N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (A t 2 0*P t+A t 2 1*Q t+A t 2 2*N t) (Icc 0 T) t)
    (hclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j-idealRayEntry β i j| ≤ e)
    (hinitial : norm3 (P 0) (Q 0) (N 0-1) ≤ e) :
    ∀ t ∈ Icc 0 T,
      norm3 (P t-β*t^2) (Q t+2*β*t) (N t-1) ≤ 200*e*Θ^5 ∧ 1/2 ≤ N t := by
  obtain ⟨P', hPeq, hP'⟩ := exists_extension hT0 hP
  obtain ⟨Q', hQeq, hQ'⟩ := exists_extension hT0 hQ
  obtain ⟨N', hNeq, hN'⟩ := exists_extension hT0 hN
  have hPe : ∀ t ∈ Icc 0 T, HasDerivAt P'
      (A t 0 0*P' t+A t 0 1*Q' t+A t 0 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hP' t ht
  have hQe : ∀ t ∈ Icc 0 T, HasDerivAt Q'
      (A t 1 0*P' t+A t 1 1*Q' t+A t 1 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hQ' t ht
  have hNe : ∀ t ∈ Icc 0 T, HasDerivAt N'
      (A t 2 0*P' t+A t 2 1*Q' t+A t 2 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hN' t ht
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have hi : norm3 (P' 0) (Q' 0) (N' 0-1) ≤ e := by
    simpa only [hPeq h0, hQeq h0, hNeq h0] using hinitial
  have h := ray_closeness_of_coefficient_error hβ hβupper hΘ hT0.le hT he hsmall
    hAc hPe hQe hNe hclose hi
  intro t ht
  simpa only [hPeq ht, hQeq ht, hNeq ht] using h t ht

end EulerPacketMovingFrame
