module

public import Euler.SobolevWordValueIdentity
public import Euler.ProjectedEnergyForcing
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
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

@[expose] public section

/-! Exact energy forcing from the literal raw, projected, and signed-pressure field identities. -/

noncomputable section

namespace EulerProjectedForcingFields

open InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevTransport EulerMildTopWord
  EulerEnergyWordCoordinates EulerSobolevWordValueIdentity EulerProjectedEnergyForcing
  EulerGevreyCorrectionForcing EulerGevreyMetricComparison EulerBaseWordMetric EulerSobolevMetricTransport

variable (period : ℝ) [Fact (0 < period)]

/-- Actual raw-source and pressure identities determine the complete differentiated forcing, independently of the chosen equivalent higher representative. -/
theorem forcing_word_of_actual_fields {s r} hs {A}
    K (K0 : CoefficientJet period standardDirection 6 A)
    N hN κ m c hc
    hpos
    hL
    z u v V
    (hzu : value period z = value period u) (hV : value period V = value period v)
    (f raw F P : SobolevSpace period s)
    (hraw : raw = transportBilinear period hs (velocityComponents κ m) hL u v+f)
    (hF : F = -(projectedSourceOperator period K κ m c hc hpos raw))
    (hP : P = -(pressureSobolevOperator period K κ m c hc hpos raw))
    I a (horder : 1+energyLength I a ≤ r) :
    word period F (energyLength_le hN I a) (energyWord I a) +
      transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) horder (energyWord I a) V) +
      A.operator (word period P (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f)
        (pressureSobolevOperator period K κ m c hc hpos
          (transportBilinear period hs (velocityComponents κ m) hL u v)) I a := by
  let D := wordOperator period (⟨⟨energyLength I a,Nat.lt_succ_of_le (energyLength_le hN I a)⟩,energyWord I a⟩ : SobolevWord s)
  let Tr := transportOperator period (by omega : 3 ≤ s) κ m z
  exact (congrArg₂ (fun x y => D x+
      Tr (boundedWordBlock period 1 (energyLength I a) horder (energyWord I a) V)+A.operator (D y)) (hF.trans (congrArg (fun x => -(projectedSourceOperator period K κ m c hc hpos x)) hraw)) (hP.trans (congrArg (fun x => -(pressureSobolevOperator period K κ m c hc hpos x)) hraw))).trans ((congrArg (fun b =>
      D (-(projectedSourceOperator period K κ m c hc hpos
        (transportBilinear period hs (velocityComponents κ m) hL u v+f)))+Tr b+
      A.operator (D (-(pressureSobolevOperator period K κ m c hc hpos
        (transportBilinear period hs (velocityComponents κ m) hL u v+f))))) (boundedWordBlock_of_value_eq period V v hV horder
            (by have := energyLength_le hN I a; omega : 1+energyLength I a ≤ s+1) (energyWord I a))).trans (projected_forcing_word period hs K K0 N hN κ m c hc hpos hL z u v hzu f I a))

end EulerProjectedForcingFields
