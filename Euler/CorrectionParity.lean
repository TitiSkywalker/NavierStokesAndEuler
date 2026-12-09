module

public import Euler.SobolevParityOperators
public import Euler.EulerCorrectionEquation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Neg

@[expose] public section

/-! Joint odd symmetry of the actual correction source and its coercive pressure. -/

noncomputable section

namespace EulerCorrectionParity

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace
  EulerSobolevCoefficientPressure EulerSobolevTransport EulerCorrectionOperators
  EulerCylinderReflection EulerGradientReflection EulerSobolevReflection EulerSobolevParityOperators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact equivariance of the residual plus the linearized quadratic increment. -/
theorem linearized_source_equivariant (R : X →L[ℝ] X) (S : Y →L[ℝ] Y)
    B C z r
    (hB : ∀ u v, S (B u v) = B (R u) (R v)) (hC : ∀ u, S (C u) = C (R u))
    (hz : R z = z) (hr : S r = r) e :
    S (r + linearize B C z e + B e e) = r + linearize B C z (R e) + B (R e) (R e) := by aesop

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev additive normed-group instance. -/
local instance correctionParityGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance. -/
local instance correctionParitySpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Signed reflection on Sobolev fields has the literal signed L² value. -/
theorem value_oddReflection {q} u :
    value period (oddReflection period q u) = -reflection period (value period u) := by
  change -value period (sobolevReflection period q u) = _
  rw [value_sobolevReflection]

/-- The literal non-pressure correction source has odd-reflection symmetry
under the source's actual even linear and odd quadratic coefficients. -/
theorem rawSource_oddReflection {q} hq {T} [TopologicalSpace T]
    (D : CorrectionData period q T) t
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) = -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q+1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    e :
    oddReflection period q (D.rawSource period hq t e) =
      D.rawSource period hq t (oddReflection period (q+1) e) := by
  let L := velocityComponents D.κ D.direction
  let hB := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  let F := eulerBilinear period hq L hB (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
  let C := (coefficientSobolevOperator period (D.linear.jet t)).comp (truncateOperator period q)
  have hF (u v : SobolevSpace period (q+1)) : oddReflection period q (F u v) =
      F (oddReflection period (q+1) u) (oddReflection period (q+1) v) :=
    eulerBilinear_oddReflection period hq L hB (fun i => (D.quadratic i).coefficient t)
      (fun i => (D.quadratic i).jet t) hQ u v
  have hC (u : SobolevSpace period (q+1)) : oddReflection period q (C u) = C (oddReflection period (q+1) u) :=
    ((fun {q : ℕ} {A : SmoothCoefficient period}
      (K : CoefficientJet period standardDirection q A)
      (hA : ∀ x, A.coefficient (-x) = A.coefficient x) u ↦ show oddReflection period q (coefficientSobolevOperator period K u) =
        coefficientSobolevOperator period K (oddReflection period q u) by
        simp only [oddReflection_apply, map_neg]
        exact congrArg neg (coefficient_reflection period K hA u)) (D.linear.jet t) hL (truncateOperator period q u)).trans
      (congrArg (coefficientSobolevOperator period (D.linear.jet t)) ((fun {q : ℕ} u ↦ show truncateOperator period q (oddReflection period (q+1) u) =
        oddReflection period q (truncateOperator period q u) by
          simp only [oddReflection_apply, map_neg]
          exact congrArg neg (truncate_reflection period u)) u).symm)
  exact linearized_source_equivariant (oddReflection period (q+1)) (oddReflection period q) F C
    (D.approximation t) (D.residual t) hF hC hz hr e

/-- The literal projected nonlinear correction equation has the required
odd symmetry, derived from the concrete parity of its prescribed fields. -/
theorem correction_source_oddReflection {q} hq {T} [TopologicalSpace T]
    (D : CorrectionData period q T) t
    (hG : ∀ x, (D.metric.coefficient t).coefficient (-x) = (D.metric.coefficient t).coefficient x)
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) = -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q+1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    e :
    oddReflection period q ((D.coefficients period hq).apply t e) =
      (D.coefficients period hq).apply t (oddReflection period (q+1) e) := by
  change oddReflection period q (-(projectedSourceOperator period (D.metric.jet t) D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e))) = _
  simp only [map_neg]
  exact congrArg neg (((fun {q : ℕ} {A : SmoothCoefficient period}
      K
      (hA : ∀ x, A.coefficient (-x) = A.coefficient x)
      κ m c hc
      (hB : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v,v⟫_ℝ) u ↦ show oddReflection period q (projectedSourceOperator period K κ m c hc hB u) =
        projectedSourceOperator period K κ m c hc hB (oddReflection period q u) by
      simp only [oddReflection_apply, map_neg]
      exact congrArg neg (projectedSource_reflection period K hA κ m c hc hB u)) (D.metric.jet t) hG D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)).trans
    (congrArg (projectedSourceOperator period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos
      (D.metric_pos t)) (rawSource_oddReflection period hq D t hL hQ hz hr e)))

end EulerCorrectionParity
