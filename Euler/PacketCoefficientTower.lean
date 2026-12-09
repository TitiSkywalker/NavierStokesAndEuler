module

public import Euler.PacketCylinderCoefficientData
public import Euler.CoefficientPathSobolev
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

/-! Actual packet matrix coefficients provide the complete coefficient
towers required by the all-order nonlinear correction construction. -/

noncomputable section

namespace EulerPacketCylinderField.MatrixCoefficient

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevCoefficientPressure EulerCoefficientPath EulerLpCylinderRectangular
  EulerPacketPointJets

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {raw : Domain → Space →L[ℝ] Space}

def toCoefficientTower (A : MatrixCoefficient T raw) :
    EulerAllOrderCorrectionData.CoefficientTower P T where
  coefficient := smoothCoefficient P A.path A.orbit
  jet q t := coefficientJet P A.path A.orbit q t
  continuous q := sobolevOperator_continuous P A.path A.orbit q

@[simp] theorem toCoefficientTower_coefficient (A : MatrixCoefficient T raw)
    t x :
    ((A.toCoefficientTower P).coefficient t).coefficient x = A.path t x.1 := rfl

theorem toCoefficientTower_operator (A : MatrixCoefficient T raw)
    t :
    ((A.toCoefficientTower P).coefficient t).operator = fullOperatorMap P (A.path t) := by aesop

theorem toCoefficientTower_operator_continuous (A : MatrixCoefficient T raw) :
    Continuous (fun t => ((A.toCoefficientTower P).coefficient t).operator) :=
  smoothCoefficient_operator_continuous P A.path A.orbit

theorem toCoefficientTower_sobolev_value (A : MatrixCoefficient T raw)
    q t u :
    value P (coefficientSobolevOperator P ((A.toCoefficientTower P).jet q t) u) =
      fullOperatorMap P (A.path t) (value P u) := by aesop

end EulerPacketCylinderField.MatrixCoefficient
