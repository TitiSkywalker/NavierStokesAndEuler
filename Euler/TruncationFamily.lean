module
public import Euler.SmoothTimeField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ITauto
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
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Concrete data required of compact solenoidal velocity truncations.
The actual radial-potential construction supplies this record separately. -/
noncomputable section

open Set MeasureTheory EulerSmoothLimit
open scoped ContDiff

namespace Euler.ComparatorBridge

/-- A family of smooth bounded truncations on a fixed unit time interval,
with uniform kinetic energy and agreement inside the prescribed radius. -/
structure FiniteEnergyTruncationFamily (v : Space → ℝ → Space) where
  coefficient : ℝ → SmoothTimeField (Icc (0 : ℝ) 1) Space Space
  energy : ℝ
  divergence : ∀ R, 0 < R → ∀ t x,
    EulerSmoothLimit.divergence ((coefficient R).field t : Space → Space) x = 0
  memLp : ∀ R, 0 < R → ∀ t, MemLp ((coefficient R).field t : Space → Space) 2 volume
  energy_bound : ∀ R, 0 < R → ∀ t,
    (∫ x, ‖(coefficient R).field t x‖ ^ 2) ≤ energy
  agrees : ∀ R, 0 < R → ∀ t : Icc (0 : ℝ) 1, ∀ x, ‖x‖ < R →
    (coefficient R).field t x = v x t

end Euler.ComparatorBridge
