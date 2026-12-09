module

public import Euler.CoefficientCostMonotone
public import Euler.PacketCylinderTermBudget
public import Euler.PacketCylinderCoefficientBounds
public import Euler.PacketCorrectionCoefficientBudget
public import Euler.PacketMatrixCoefficientGevrey
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Polynomial

@[expose] public section

/-! Fixed polynomials majorize all primitive coefficient constants of the
packet correction. The pressure inverse is the genuine fixed-order recursion. -/

noncomputable section

namespace EulerPacketCorrectionPrimitive

open EulerParameterWordGevrey EulerCoefficientJetPressureBounds
  EulerPacketCorrectionCoefficients EulerPolynomialCost EulerCylinderPathProduct

def metricEnvelope (X : ℝ) : ℝ := correctionMetricEnvelope X X
def linearEnvelope (X : ℝ) : ℝ := correctionLinearEnvelope X X X
def quadraticEnvelope (X : ℝ) : ℝ := correctionQuadraticEnvelope X X X
def radiusEnvelope (X : ℝ) : ℝ := 1+(1+metricEnvelope X)*(64*X)+64*X
def pressureEnvelope (X : ℝ) : ℝ :=
  1+pressureCost ((1+X)^2)⁻¹ (metricEnvelope X) 5+
    pressureCost ((1+X)^2)⁻¹ (metricEnvelope X) 6
def multiplierEnvelope (X : ℝ) : ℝ := 3*sobolevCoefficientAmplitude (Fin 4) 6 X X
def termEnvelope (P : ℝ) [Fact (0 < P)] (X : ℝ) : ℝ :=
  2*(1+multiplierEnvelope X+9*productBlockConstant P*multiplierEnvelope X)
def primitiveEnvelope (P : ℝ) [Fact (0 < P)] (X : ℝ) : ℝ :=
  1+(1+X)+X^2+3*X*X*X+2*X*X+metricEnvelope X+linearEnvelope X+
    quadraticEnvelope X+radiusEnvelope X+pressureEnvelope X+
    multiplierEnvelope X+termEnvelope P X

def metricPolynomial : Polynomial ℝ :=
  coefficientPolynomial 6 (4*X) (3*X*X)
def linearPolynomial : Polynomial ℝ :=
  2*coefficientPolynomial 6 (4*X) (6*X*X)
def quadraticPolynomial : Polynomial ℝ :=
  6*coefficientPolynomial 6 (4*X) (3*X*(X*X))
def radiusPolynomial : Polynomial ℝ :=
  1+(1+metricPolynomial)*(64*X)+64*X
def pressurePolynomialEnvelope : Polynomial ℝ :=
  1+pressurePolynomial ((1+X)^2) metricPolynomial 5+
    pressurePolynomial ((1+X)^2) metricPolynomial 6
def multiplierPolynomial : Polynomial ℝ :=
  3*coefficientPolynomial 6 X X
def termPolynomial (P : ℝ) [Fact (0 < P)] : Polynomial ℝ :=
  2*(1+multiplierPolynomial+9*C (productBlockConstant P)*multiplierPolynomial)
def primitivePolynomial (P : ℝ) [Fact (0 < P)] : Polynomial ℝ :=
  let X : Polynomial ℝ := X
  1+(1+X)+X^2+3*X*X*X+2*X*X+metricPolynomial+linearPolynomial+
    quadraticPolynomial+radiusPolynomial+pressurePolynomialEnvelope+
    multiplierPolynomial+termPolynomial P

attribute [local simp] eval_ofNat

attribute [local simp] eval_mul

attribute [local simp] eval_X

attribute [local simp] coefficientPolynomial_eval

theorem metricPolynomial_eval X : metricPolynomial.eval X=metricEnvelope X := by simp [metricPolynomial, metricEnvelope, correctionMetricEnvelope]

theorem radiusPolynomial_eval X : radiusPolynomial.eval X=radiusEnvelope X := by simp [radiusPolynomial, radiusEnvelope, eval_add, eval_one, metricPolynomial_eval]

theorem multiplierPolynomial_eval X : multiplierPolynomial.eval X=multiplierEnvelope X := by simp [multiplierPolynomial, multiplierEnvelope]

theorem primitivePolynomial_eval P [Fact (0 < P)] X :
    (primitivePolynomial P).eval X=primitiveEnvelope P X := by simp [primitivePolynomial, primitiveEnvelope, eval_add, eval_one, eval_pow, metricPolynomial_eval, radiusPolynomial_eval, multiplierPolynomial_eval, linearPolynomial, linearEnvelope, correctionLinearEnvelope, quadraticPolynomial, quadraticEnvelope, correctionQuadraticEnvelope, pressurePolynomialEnvelope, pressureEnvelope, pressurePolynomial_eval, termPolynomial, termEnvelope, eval_C]

theorem primitive_components P X [Fact (0 < P)] (hX : 0 ≤ X) :
    1 ≤ primitiveEnvelope P X ∧ 1+X ≤ primitiveEnvelope P X ∧
    X^2 ≤ primitiveEnvelope P X ∧ 3*X*X*X ≤ primitiveEnvelope P X ∧
    2*X*X ≤ primitiveEnvelope P X ∧ metricEnvelope X ≤ primitiveEnvelope P X ∧
    linearEnvelope X ≤ primitiveEnvelope P X ∧ quadraticEnvelope X ≤ primitiveEnvelope P X ∧
    radiusEnvelope X ≤ primitiveEnvelope P X ∧ pressureEnvelope X ≤ primitiveEnvelope P X ∧
    multiplierEnvelope X ≤ primitiveEnvelope P X ∧ termEnvelope P X ≤ primitiveEnvelope P X := by
  have hm : 0 ≤ metricEnvelope X :=
    sobolevCoefficientAmplitude_nonneg 6 (4*X) (3*X*X) (by positivity) (by positivity)
  have hl : 0 ≤ linearEnvelope X := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 (4*X) (6*X*X) (by positivity) (by positivity))
  have hq : 0 ≤ quadraticEnvelope X := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 (4*X) (3*X*(X*X)) (by positivity) (by positivity))
  have hr : 0 ≤ radiusEnvelope X := by unfold radiusEnvelope; positivity
  have h5 := pressureCost_nonneg ((1+X)^2)⁻¹ (metricEnvelope X) (by positivity) hm 5
  have h6 := pressureCost_nonneg ((1+X)^2)⁻¹ (metricEnvelope X) (by positivity) hm 6
  have hp : 0 ≤ pressureEnvelope X := by unfold pressureEnvelope; positivity
  have hb : 0 ≤ multiplierEnvelope X := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 X X hX hX)
  have ht : 0 ≤ termEnvelope P X := by
    have hc := productBlockConstant_nonneg P
    unfold termEnvelope
    positivity
  have h1 : 0 ≤ 1+X := by positivity
  have h2 : 0 ≤ X^2 := sq_nonneg X
  have h3 : 0 ≤ 3*X*X*X := by positivity
  have h4 : 0 ≤ 2*X*X := by positivity
  unfold primitiveEnvelope
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end EulerPacketCorrectionPrimitive
