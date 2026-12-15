module
public import Euler.SobolevPressureResolvent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Euler.ResolventCalculus
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Time regularity of the actual Sobolev pressure inverse, derived from its genuine resolvent. -/

noncomputable section

namespace EulerSobolevCoefficientPressure

open InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerResolventCalculus
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group of Sobolev endomorphisms, named to keep instance inference shallow. -/
local instance sobolevEndNormedGroup (q : ℕ) :
    NormedAddCommGroup (SobolevSpace period q →L[ℝ] SobolevSpace period q) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The inherited real normed-space structure of Sobolev endomorphisms. -/
local instance sobolevEndNormedSpace (q : ℕ) :
    NormedSpace ℝ (SobolevSpace period q →L[ℝ] SobolevSpace period q) :=
  ContinuousLinearMap.toNormedSpace

/-- Coefficient-multiplier continuity implies continuity of the actual pressure operator in Hq norm. -/
theorem pressureSobolev_continuousAt {α : Type*} [TopologicalSpace α] {q : ℕ}
    (A : α → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ) (t : α)
    (hM : ContinuousAt (fun s => coefficientSobolevOperator period (K s)) t) :
    ContinuousAt (fun s => pressureSobolevOperator period (K s) κ m c hc (hpos s)) t := by
  apply continuousAt_of_resolvent
    (fun s => pressureSobolevOperator period (K s) κ m c hc (hpos s))
    (fun s => coefficientSobolevOperator period (K s)) _ t hM
  intro s r
  exact pressure_resolvent period (K s) (K r) κ m c c hc hc (hpos s) (hpos r)

/-- The actual pressure-corrected source operator is continuous whenever the coefficient multiplier is continuous. -/
theorem projectedSource_continuousAt {α : Type*} [TopologicalSpace α] {q : ℕ}
    (A : α → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ) (t : α)
    (hM : ContinuousAt (fun s => coefficientSobolevOperator period (K s)) t) :
    ContinuousAt (fun s => projectedSourceOperator period (K s) κ m c hc (hpos s)) t := by
  have hP := pressureSobolev_continuousAt period A K κ m c hc hpos t hM
  have hMP := hM.clm_comp hP
  exact hMP.const_sub (ContinuousLinearMap.id ℝ (SobolevSpace period q))

end EulerSobolevCoefficientPressure
