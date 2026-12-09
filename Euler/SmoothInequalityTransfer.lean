module

public import Euler.HeatAllOrders
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
open Filter

@[expose] public section

/-! Transfer of continuous real inequalities from actual smooth H∞ representatives to finite Sobolev fields. -/

noncomputable section

namespace EulerSmoothInequalityTransfer

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMetricTransport EulerSobolevHeat
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every continuous inequality proved for actual smooth H∞ representatives passes to the genuine finite Sobolev space. -/
theorem binary_le_of_smooth {q}
    (F G : SobolevSpace period q × SobolevSpace period q → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hbound : ∀ (u v : SobolevSpace period q) (f g : LiftDomain period → Vector3),
      (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f →
      (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) →
      F (u,v) ≤ G (u,v)) u v : F (u,v) ≤ G (u,v) := by
  let U : ℕ → SobolevSpace period q := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)
  let V : ℕ → SobolevSpace period q := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n v)
  have hp : Tendsto (fun n => (U n,V n)) atTop (𝓝 (u,v)) := (smoothApprox_tendsto period u : Tendsto U atTop (𝓝 u)).prodMk_nhds (smoothApprox_tendsto period v : Tendsto V atTop (𝓝 v))
  apply le_of_tendsto_of_tendsto ((hF.tendsto (u,v)).comp hp : Tendsto (fun n => F (U n,V n)) atTop (𝓝 (F (u,v)))) ((hG.tendsto (u,v)).comp hp : Tendsto (fun n => G (U n,V n)) atTop (𝓝 (G (u,v))))
  apply Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  exact hbound (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerSmoothInequalityTransfer
