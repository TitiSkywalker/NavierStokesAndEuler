module
public import Euler.IntegralPathLimit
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
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Lifting an actual continuous evolution equation through an injective bounded linear map. -/

noncomputable section

namespace EulerInjectivePathDerivative

open MeasureTheory Set EulerVolterraConvolution EulerIntegralPathLimit
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bounded linear map commutes with the integral of an actual continuous time path. -/
theorem map_pathIntegral (L : E →L[ℝ] F) (T : ℝ) (hT : 0 ≤ T) (a b : ℝ)
    (f : C(Icc (0 : ℝ) T,E)) :
    L (pathIntegralOperator T hT a b f) =
      pathIntegralOperator T hT a b (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) := (L.intervalIntegral_comp_comm ((extendPath_continuous T hT f).intervalIntegrable a b)).symm

/-- An evolution equation in the weaker space gives its exact integral equation in the stronger space when the embedding is injective and the proposed derivative is continuous there. -/
theorem integral_equation_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : Icc (0 : ℝ) T) :
    u t = u ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t.val f := by
  apply hL
  rw [L.map_add,map_pathIntegral L T hT 0 t.val f]
  exact integral_equation_of_hasDerivAt T hT (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) u)
    (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) hd t

/-- A continuous stronger-space right-hand side lifts a genuine derivative equation through an injective bounded embedding, without assuming the stronger derivative exists. -/
theorem hasDerivAt_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT u) (extendPath T hT f t) t := by
  exact hasDerivAt_of_integral_equation T hT u f
    (integral_equation_of_injective_map L hL T hT u f hd) t ht

end EulerInjectivePathDerivative
