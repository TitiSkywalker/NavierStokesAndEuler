module

public import Euler.EnergyWordCoordinates
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Euler.TransportL2Time

@[expose] public section

/-! Exact identification of the limiting actual metric forcing with the seven spatial correction terms. -/

noncomputable section

namespace EulerEnergyForcingIdentity

open InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevTransport EulerSobolevL2Product
  EulerSobolevMetricTransport EulerGevreyDifferentiatedEquation EulerGevreyCorrectionForcing
  EulerEnergyWordCoordinates EulerGevreyMetricComparison EulerBaseWordMetric EulerMildTopWord
  EulerSobolevWordLevel

variable (period : ℝ) [Fact (0 < period)]

/-- The actual H¹→L² transport depends only on the underlying velocity field, independently of its Sobolev order. -/
theorem transportOperator_of_value_eq {p q} hp hq κ m
    (u : SobolevSpace period p) (v : SobolevSpace period q) (huv : value period u = value period v)
    e : transportOperator period hp κ m u e = transportOperator period hq κ m v e := by
  simp only [transportOperator_apply]
  exact Finset.sum_congr rfl (fun i _ => scalarProduct_of_value_eq period hp hq
    (velocityComponents κ m i) u v huv (value period (derivativeOperator period 0 i e)))

/-- The literal metric transport of a concatenated energy word is exactly the top transport in the spatial telescope. -/
theorem metric_topTransport {s N} (hs : 6 ≤ s) hN κ m
    z (u v : SobolevSpace period (s+1))
    (hzu : value period z = value period u) I a :
    transportOperator period (by omega : 3 ≤ s) κ m z
      (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) v) =
      topTransport period N hN (velocityComponents κ m) u v I a := by
  rw [topTransport_block period hN I a v]
  change _ = EulerTransportL2Bilinear.transportL2Bilinear period (by norm_num : 3 ≤ 7) (velocityComponents κ m)
    (restrictOperator period (by omega : 7 ≤ s+1) u) _
  simp only [EulerTransportL2Bilinear.transportL2Bilinear_eq_metric]
  apply transportOperator_of_value_eq period (by omega : 3 ≤ s) (by norm_num : 3 ≤ 7) κ m z _ _ _
  exact hzu

/-- Negating a genuine Sobolev field negates every exact external/base energy word. -/
theorem energyValues_neg {s} q N hN (u : SobolevSpace period s)
    I a :
    energyValues period q N hN (-u) I a = -energyValues period q N hN u I a := by simp [← energyWordOperator_apply, map_neg]

/-- The actual source-plus-transport-plus-signed-pressure forcing equals precisely the seven correction terms. -/
theorem forcing_word_telescope {s} hs {A}
    K (K0 : CoefficientJet period standardDirection 6 A)
    N hN κ m
    hL
    z u v (hzu : value period z = value period u)
    (f p0 p1 : SobolevSpace period s) I a :
    word period (-(transportBilinear period hs (velocityComponents κ m) hL u v + f -
      coefficientSobolevOperator period K p0 - coefficientSobolevOperator period K p1))
      (energyLength_le hN I a) (energyWord I a) +
      transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) v) +
      A.operator (word period (-(p0+p1)) (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f p0 p1 I a := by
  let raw := transportBilinear period hs (velocityComponents κ m) hL u v + f -
    coefficientSobolevOperator period K p0 - coefficientSobolevOperator period K p1
  have hn (v' : SobolevSpace period s) :
      word period (-v') (energyLength_le hN I a) (energyWord I a) = -energyValues period 6 N hN v' I a :=
    (energyValues_eq_word period 6 N hN I a (-v')).symm.trans
      (energyValues_neg period 6 N hN v' I a)
  have he := congrFun (congrFun (correction_differentiated_identity period hs K K0 N hN
    (velocityComponents κ m) hL u v f p0 p1) I) a
  simp [Pi.sub_apply] at he
  change word period (-raw) (energyLength_le hN I a) (energyWord I a) + _ + _ = _
  rw [hn raw, ((congrArg A.operator (hn (p0+p1))).trans (map_neg A.operator _) : A.operator (word period (-(p0+p1)) (energyLength_le hN I a) (energyWord I a)) =
      -(A.operator (energyValues period 6 N hN (p0+p1) I a))), (metric_topTransport period hs hN κ m z u v hzu I a)]
  change energyValues period 6 N hN raw I a = _ at he
  simp only [he]
  abel

end EulerEnergyForcingIdentity
