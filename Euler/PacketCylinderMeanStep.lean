module

public import Euler.MeanPacketContract
public import Euler.MeanPacketCylinderFields
public import Euler.PacketCylinderHighMean
public import Euler.PacketCylinderAngularRegularity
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
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude

@[expose] public section

/-! The recursive mean forcing is sent to the actual source inverse, then returned as a true cylinder field. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (D : EulerMeanPacketProvider.Data)
  {O : Operators} {p : ℕ} {a : ℕ → Profile}

def PrefixFields.meanForcing (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 1 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure)) :
    EulerMeanPacketProvider.Forcing D (EulerPacketProfileRecursion.meanForce O p a) := by
  simpa only [EulerPacketProfileRecursion.meanForce,C.period_eq] using
    (F.knownForce C hp D.T_pos Ct hCt pressure).meanForcing D

def PrefixFields.meanResultField (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 1 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D) :
    Field P D.T (meanResult O p a).1 :=
  (EulerMeanPacketProvider.meanSolveCylinderField P D (EulerPacketProfileRecursion.meanForce O p a)
    ⟨F.meanForcing D C hp Ct hCt pressure⟩).congr (fun _ _ _ => by rw [meanResult,hmean])

theorem PrefixFields.meanResult_angleIndependent (F : PrefixFields P D.T p a)
    (C : CoefficientData P D.T O) (hp : 1 ≤ p) {corrector_t : VectorField}
    (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D)
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    (meanResult O p a).1 (t,(x,θ)) = (meanResult O p a).1 (t,(x,0)) := by
  rw [meanResult,hmean]
  exact (EulerMeanPacketProvider.meanSolve_angle_independent D
    (EulerPacketProfileRecursion.meanForce O p a) ⟨F.meanForcing D C hp Ct hCt pressure⟩ t x θ 0).1

/-- The new mean in this witness is obtained from the constructed source mean inverse. -/
def PrefixFields.actualHighForce (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 2 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D) :
    Field P D.T (EulerPacketProfileRecursion.highForce O p a) :=
  F.highForce C hp D.T_pos Ct hCt pressure
    (F.meanResultField D C (by omega) Ct hCt pressure hmean)

theorem PrefixFields.actualHighForce_mean_zero (F : PrefixFields P D.T p a)
    (C : CoefficientData P D.T O) (hp : 2 ≤ p) {corrector_t : VectorField}
    (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D)
    (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, EulerPacketProfileRecursion.highForce O p a (t,(x,θ))) = 0 :=
  F.highForce_mean_zero C hp D.T_pos Ct hCt pressure
    (F.meanResultField D C (by omega) Ct hCt pressure hmean)
    (F.meanResult_angleIndependent D C (by omega) Ct hCt pressure hmean) t x

end EulerPacketCylinderField
