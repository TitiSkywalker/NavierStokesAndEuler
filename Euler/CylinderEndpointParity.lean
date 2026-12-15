module
public import Euler.CylinderEndpointForcing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
public import Euler.CylinderDirichletParity
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual odd terminal data give odd endpoint histories under even coefficients. -/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerCylinderFieldReflection

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)
  (hQ : ∀ t x, D.Q t (-x) = D.Q t x)
  (hQ₁ : ∀ t x, D.Q₁ t (-x) = D.Q₁ t x)
  (hH : ∀ t x, D.H t (-x) = D.H t x)
  (Y : CylinderL2 P U) (hY : reflection P Y = -Y)

include hQ₁ hY in
omit [CompleteSpace U] [CompleteSpace E] in
theorem endpointForcing_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointForcing P Y t) = -D.endpointForcing P Y t := by
  change reflection P ((2 : ℝ) • fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y)) =
    -((2 : ℝ) • fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y))
  rw [map_smul,reflection_fullOperator P (D.Q₁ t) (hQ₁ t),map_smul,hY,smul_neg,map_neg,smul_neg]

include hQ hQ₁ hH hY

theorem endpointCoordinate_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointCoordinate P Y t) = -D.endpointCoordinate P Y t := by
  rw [D.endpointCoordinate_eq_const_sub P Y t,map_sub,map_smul,hY,smul_neg,
    D.velocityPath_odd P hQ hQ₁ hH (D.endpointForcing P Y) (D.endpointForcing_odd P hQ₁ Y hY) t]
  module

theorem endpointVelocity_odd (t : Icc (0 : ℝ) T) :
    reflection P (D.endpointVelocity P Y t) = -D.endpointVelocity P Y t := by
  change reflection P (fullOperatorMap P (D.Q t) (D.endpointCoordinate P Y t)) = _
  rw [reflection_fullOperator P (D.Q t) (hQ t),D.endpointCoordinate_odd P hQ hQ₁ hH Y hY t,map_neg]
  rfl

end EulerCylinderDirichlet.Coefficients
