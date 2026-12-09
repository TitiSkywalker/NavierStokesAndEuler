module

public import Euler.PacketCylinderForcingParity
public import Euler.PacketCylinderMeanStep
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
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Euler.MeanPacketParity
open EulerMeanPacketProvider

@[expose] public section

/-! The actual mean step and literal high-force expression preserve joint odd parity. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

structure CoefficientEven (T : ℝ) (O : Operators) : Prop where
  inverse : ∀ (t : Icc (0 : ℝ) T) x θ, O.inverseFrame (t,(-x,-θ)) = O.inverseFrame (t,(x,θ))
  strain : ∀ (t : Icc (0 : ℝ) T) x θ, O.strain (t,(-x,-θ)) = O.strain (t,(x,θ))
  normal : ∀ (t : Icc (0 : ℝ) T) x θ, O.normal (t,(-x,-θ)) = O.normal (t,(x,θ))

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixFields.meanForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (E : CoefficientEven T O) (hp : 1 ≤ p) (hT : 0 < T)
    {corrector_t} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd T (pressureGradient (a (p-1)).highPressure)) :
    JointOdd T (EulerPacketProfileRecursion.meanForce O p a) := by
  simpa [EulerPacketProfileRecursion.meanForce,C.period_eq] using ((F.knownForce C hp hT Ct hCt pressure).angleMean_odd (F.knownForce_odd H C hp hT Ct hCt hpressure E.inverse E.strain E.normal))

theorem PrefixFields.highForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (E : CoefficientEven T O) (hp : 2 ≤ p) (hT : 0 < T)
    {corrector_t} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd T (pressureGradient (a (p-1)).highPressure))
    (hnewMean : JointOdd T (meanResult O p a).1) :
    JointOdd T (EulerPacketProfileRecursion.highForce O p a) := ((F.knownForce_odd H C (by omega) hT Ct hCt hpressure E.inverse E.strain E.normal).sub (F.meanForce_odd H C E (by omega) hT Ct hCt pressure hpressure)).sub ((SpatialJetField.ofField O.interval (F.high 1 (by omega))).fastAdvection_odd
      (J := slicedJet O.interval (meanResult O p a).1) O.normal E.normal (hnewMean : JointOdd T (fun z => (slicedJet O.interval (meanResult O p a).1 z).1)) (H.high 1 (by omega) : JointOdd T (fun z => (slicedJet O.interval (a 1).high z).1)))

theorem PrefixFields.actualMean_odd M
    (F : PrefixFields P M.T p a) (H : PrefixOdd M.T p a)
    (C : CoefficientData P M.T O) (E : CoefficientEven M.T O)
    (hM : EvenData M) (hp : 1 ≤ p)
    {corrector_t} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P M.T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd M.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = meanSolve M) :
    JointOdd M.T (meanResult O p a).1 := by
  intro t x θ
  rw [meanResult,hmean]
  exact meanSolve_odd M hM _ ⟨F.meanForcing M C hp Ct hCt pressure⟩
    (fun s y => by simpa [neg_zero] using (F.meanForce_odd H C E hp M.T_pos Ct hCt pressure hpressure) s y 0) t x θ

theorem PrefixFields.actualHighForce_odd M
    (F : PrefixFields P M.T p a) (H : PrefixOdd M.T p a)
    (C : CoefficientData P M.T O) (E : CoefficientEven M.T O)
    (hM : EvenData M) (hp : 2 ≤ p)
    {corrector_t} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P M.T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd M.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = meanSolve M) :
    JointOdd M.T (EulerPacketProfileRecursion.highForce O p a) :=
  F.highForce_odd H C E hp M.T_pos Ct hCt pressure hpressure
    (F.actualMean_odd M H C E hM (by omega) Ct hCt pressure hpressure hmean)

end EulerPacketCylinderField
