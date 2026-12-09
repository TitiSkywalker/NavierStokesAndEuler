module

public import Euler.CorrectionTime
public import Euler.SobolevNonlinearCompatibility
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Exact restriction and time continuity of the actual order-zero correction source. -/

noncomputable section

namespace EulerSobolevCorrectionCompatibility

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevNonlinearCompatibility
  EulerSobolevL2Product EulerGevreyOrderZero EulerAsymmetricTransport EulerVectorCylinder
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance correctionCompatGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance correctionCompatSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The full actual order-zero source agrees exactly with its lower-order construction. -/
theorem restrict_orderZeroSource {p q} hp hq hqp
    L hL
    A0 (KP0 : CoefficientJet period standardDirection p A0)
    (KQ0 : CoefficientJet period standardDirection q A0) (A : Fin 3 → SmoothCoefficient period)
    (KP : ∀ i, CoefficientJet period standardDirection p (A i))
    (KQ : ∀ i, CoefficientJet period standardDirection q (A i))
    z r e :
    restrictOperator period hqp (orderZeroSource period hp L hL (coefficientSobolevOperator period KP0)
      (fun i => coefficientSobolevOperator period (KP i)) z r e) =
      orderZeroSource period hq L hL (coefficientSobolevOperator period KQ0)
        (fun i => coefficientSobolevOperator period (KQ i))
        (restrictOperator period (Nat.succ_le_succ hqp) z) (restrictOperator period hqp r) (restrictOperator period hqp e) := by
  simp [orderZeroSource, map_add, (fun {p q : ℕ} hp hq (hqp : q ≤ p)
      L hL
      z e ↦ show restrictOperator period hqp (backgroundDrift period hp L hL z e) =
        backgroundDrift period hq L hL (restrictOperator period (Nat.succ_le_succ hqp) z) (restrictOperator period hqp e) by exact restrict_asymmetricTransport period hp hq hqp L hL e z) hp hq hqp L hL,
    restrict_coefficient period hqp KP0 KQ0, (fun {p q : ℕ} hp hq hqp
      A
      (KP : ∀ i, CoefficientJet period standardDirection p (A i))
      (KQ : ∀ i, CoefficientJet period standardDirection q (A i)) (u v : SobolevSpace period p) ↦ show restrictOperator period hqp (algebraicAt period hp (fun i => coefficientSobolevOperator period (KP i)) u v) =
        algebraicAt period hq (fun i => coefficientSobolevOperator period (KQ i))
          (restrictOperator period hqp u) (restrictOperator period hqp v) by
        simp [algebraicAt, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [restrict_coefficient period hqp (KP i) (KQ i), restrict_productHq period hp hq hqp (coordinate 3 i) (coordinate_norm_le 3 i)]) hp hq hqp A KP KQ,
    restrictOperator_truncate, truncate_restrictOperator]

/-- A continuous coefficient and two continuous energy-order paths give a continuous actual algebraic term. -/
theorem algebraicAt_continuous {s} hs {T} [TopologicalSpace T]
    (C : T → Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (hC : ∀ i, Continuous (C · i)) u v
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => algebraicAt period hs (C t) (u t) (v t)) := by
  apply continuous_finsetSum
  intro i _
  apply (hC i).clm_apply (((productHqBilinear period hs (coordinate 3 i) (coordinate_norm_le 3 i)).continuous.comp hu).clm_apply hv)

/-- The actual order-zero source is continuous at the energy Sobolev level, without an additional error derivative. -/
theorem orderZeroSource_continuous {s} hs {T} [TopologicalSpace T]
    L hL
    (C0 : T → SobolevSpace period s →L[ℝ] SobolevSpace period s) (hC0 : Continuous C0)
    (C : T → Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (hC : ∀ i, Continuous (C · i))
    z r e
    (hz : Continuous z) (hr : Continuous r) (he : Continuous e) :
    Continuous (fun t => orderZeroSource period hs L hL (C0 t) (C t) (z t) (r t) (e t)) := by
  have hzt := (truncateOperator period s).continuous.comp hz
  exact ((((hr.add (((asymmetricTransport period hs L hL).continuous.comp he).clm_apply hz : Continuous (fun t => backgroundDrift period hs L hL (z t) (e t)))).add (hC0.clm_apply he)).add
    (algebraicAt_continuous period hs C hC _ e hzt he)).add
    (algebraicAt_continuous period hs C hC e _ he hzt)).add
    (algebraicAt_continuous period hs C hC e e he he)

end EulerSobolevCorrectionCompatibility
