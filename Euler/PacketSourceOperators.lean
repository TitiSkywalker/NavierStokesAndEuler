module

public import Euler.PacketCylinderCoefficientData
public import Euler.MeanPacketProvider
public import Euler.TransversePacketCorrectorOperator
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Literal packet operators and coefficient witnesses from the given analytic source data. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerMeanCoefficients EulerPacketPointJets EulerPacketProfileRecursion

def MatrixCoefficient.changeTime {T T' : ℝ} {raw : Domain → Space →L[ℝ] Space}
    (G : MatrixCoefficient T raw) (h : T = T') : MatrixCoefficient T' raw := h ▸ G

def VectorCoefficient.changeTime {T T' : ℝ} {raw : VectorField}
    (G : VectorCoefficient T raw) (h : T = T') : VectorCoefficient T' raw := h ▸ G

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (I : EulerTransversePacketProvider.InitialData P D)

/-- Every linear solve and the curl corrector is the concrete source construction. -/
def sourceOperators : Operators where
  interval := Icc (0 : ℝ) M.T
  period := P
  inverseFrame z := D.FInv.field (D.clamp z.1) z.2.1
  strain := D.strain
  normal := D.normalField
  meanSolve := EulerMeanPacketProvider.meanSolve M
  highSolve := EulerTransversePacketProvider.highSolve P D I
  curlCorrector := D.curlCorrector P

/-- No regularity of a solved field or abstract operator family is an input here. -/
def sourceCoefficientData (hT : M.T = D.T) : CoefficientData P M.T (sourceOperators P M D I) where
  period_eq := rfl
  interval_eq := rfl
  inverse := (show MatrixCoefficient D.T (fun z => D.FInv.field (D.clamp z.1) z.2.1) from {
    path := D.FInv.field
    orbit := D.FInv.translation_contDiff
    raw_eq := fun t _ _ => by rw [EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  strain := (show MatrixCoefficient D.T D.strain from {
    path := D.M.field
    orbit := D.M.translation_contDiff
    raw_eq := fun t _ _ => by
      simp only [EulerTransversePacketProvider.Data.strain,EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  normal := (show VectorCoefficient D.T D.normalField from {
    path := D.normal.field
    orbit := D.normal.translation_contDiff
    raw_eq := fun t _ _ => by
      simp only [EulerTransversePacketProvider.Data.normalField,EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm

end EulerPacketCylinderField
