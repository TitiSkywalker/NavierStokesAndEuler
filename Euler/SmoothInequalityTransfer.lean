module
public import Euler.HeatAllOrders
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
import Mathlib.Topology.Homotopy.Basic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Transfer of continuous real inequalities from actual smooth H∞ representatives to finite Sobolev fields. -/

noncomputable section

namespace EulerSmoothInequalityTransfer

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMetricTransport EulerSobolevHeat
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every continuous inequality proved for actual smooth H∞ representatives passes to the genuine finite Sobolev space. -/
theorem binary_le_of_smooth {q : ℕ}
    (F G : SobolevSpace period q × SobolevSpace period q → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hbound : ∀ (u v : SobolevSpace period q) (f g : LiftDomain period → Vector3),
      (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f →
      (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) →
      F (u,v) ≤ G (u,v)) (u v : SobolevSpace period q) : F (u,v) ≤ G (u,v) := by
  let U : ℕ → SobolevSpace period q := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)
  let V : ℕ → SobolevSpace period q := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hp : Filter.Tendsto (fun n => (U n,V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
  have hleft : Filter.Tendsto (fun n => F (U n,V n)) Filter.atTop (𝓝 (F (u,v))) := (hF.tendsto (u,v)).comp hp
  have hright : Filter.Tendsto (fun n => G (U n,V n)) Filter.atTop (𝓝 (G (u,v))) := (hG.tendsto (u,v)).comp hp
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  exact hbound (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerSmoothInequalityTransfer
