module
public import Euler.InjectivePathDerivative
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

/-! Genuine closed-interval derivatives lift through injective bounded embeddings. -/

noncomputable section

namespace EulerInjectivePathDerivative

open Set MeasureTheory EulerVolterraConvolution EulerIntegralPathLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous stronger-space derivative is genuine even at the interval endpoints. -/
theorem hasDerivWithinAt_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT u) (f t) (Icc (0 : ℝ) T) t := by
  have heq := integral_equation_of_injective_map L hL T hT u f hd
  have hg := ((extendPath_continuous T hT f).integral_hasStrictDerivAt 0 (t : ℝ)).hasDerivAt.const_add
    (u ⟨0,le_rfl,hT⟩)
  have hg' := hg.hasDerivWithinAt (s := Icc (0 : ℝ) T)
  rw [show extendPath T hT f (t : ℝ) = f t by simp only [extendPath,projIcc_of_mem hT t.property]] at hg'
  apply hg'.congr_of_mem _ t.property
  intro r hr
  change u (projIcc 0 T hT r) = _
  rw [projIcc_of_mem hT hr]
  exact heq ⟨r,hr⟩

end EulerInjectivePathDerivative
