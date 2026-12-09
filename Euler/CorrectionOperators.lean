module

public import Euler.SobolevCoefficientPressure
public import Euler.QuadraticSource
public import Euler.SobolevTransport
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! The literal transport and order-zero quadratic operators in the Euler correction equation. -/

noncomputable section

namespace EulerCorrectionOperators

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevL2Product EulerSobolevTransport
  EulerSobolevCoefficientPressure EulerVectorCylinder EulerMetricTransport
open scoped Topology ContDiff ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Postcompose an actual continuous bilinear map by an actual bounded operator. -/
def postcompose (A : Y →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) : X →L[ℝ] X →L[ℝ] Y :=
  (ContinuousLinearMap.compL ℝ X Y Y A).comp B

@[simp] theorem postcompose_apply A (B : X →L[ℝ] X →L[ℝ] Y) u v :
    postcompose A B u v = A (B u v) := rfl

/-- Linearization of a quadratic term about the actual approximate solution. -/
def linearize (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z : X) : X →L[ℝ] Y :=
  B z + B.flip z + C

@[simp] theorem linearize_apply B (C : X →L[ℝ] Y) z e :
    linearize B C z e = B z e + B e z + C e := rfl

/-- Continuous data give continuous linearized operators. -/
theorem linearize_continuous {T} [TopologicalSpace T]
    (B : T → X →L[ℝ] X →L[ℝ] Y) C z
    (hB : Continuous B) (hC : Continuous C) (hz : Continuous z) :
    Continuous (fun t => linearize (B t) (C t) (z t)) := ((hB.clm_apply hz).add (((ContinuousLinearMap.flipₗᵢ ℝ X X Y).continuous.comp hB : Continuous (fun t => (B t).flip)).clm_apply hz)).add hC

variable (period : ℝ) [Fact (0 < period)]

local instance sobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance sobolevRealSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance


local instance _root_.EulerCylinderSobolevSpace.instShortcutAddCommMonoidSobolevSpace_Euler_CorrectionOperators (period : ℝ) [Fact (0 < period)] (q : ℕ) : AddCommMonoid ↥(SobolevSpace period q) := inferInstance

local instance _root_.instShortcutTopologicalSpaceContinuousLinearMapClosed50b307_Euler_CorrectionOperators (period : ℝ) [Fact (0 < period)] (q : ℕ) : TopologicalSpace
  (↥(SobolevSpace period (q + 1)) →L[ℝ] ↥(SobolevSpace period q)) := inferInstance

local instance sobolevBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q) := inferInstance

/-- The actual derivative-free coordinate product on the input Sobolev level. -/
def coordinateProduct {q : ℕ} (hq : 6 ≤ q) (i : Fin 3) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  (productHqBilinear period hq (coordinate 3 i) (coordinate_norm_le 3 i)).bilinearComp
    (truncateOperator period q) (truncateOperator period q)

@[simp] theorem coordinateProduct_apply {q} hq i
    u v :
    coordinateProduct period hq i u v = productHq period hq (coordinate 3 i) (coordinate_norm_le 3 i)
      (truncateOperator period q u) (truncateOperator period q v) := rfl

/-- The actual order-zero quadratic coefficient terms, Σ Cᵢ(uᵢ v). -/
def algebraicBilinear {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  ∑ i, postcompose (C i) (coordinateProduct period hq i)

theorem algebraicBilinear_apply {q} hq
    C
    (u v : SobolevSpace period (q+1)) :
    algebraicBilinear period hq C u v = ∑ i, C i (coordinateProduct period hq i u v) := by aesop

/-- The full bilinear nonlinearity of the transformed Euler equation. -/
def eulerBilinear {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  transportBilinear period hq L hL + algebraicBilinear period hq C

/-- Actual coefficient multiplication gives precisely the classical order-zero quadratic field. -/
theorem algebraicBilinear_ae {q} hq
    (C : Fin 3 → SmoothCoefficient period) (K : ∀ i, CoefficientJet period standardDirection q (C i))
    u v f g
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    (value period (algebraicBilinear period hq (fun i => coefficientSobolevOperator period (K i)) u v) :
      LiftDomain period → Vector3) =ᵐ[liftMeasure period]
        (fun x => ∑ i, f x i • (C i).coefficient x (g x)) := by
  rw [algebraicBilinear_apply]
  change ((valueOperator period q) (∑ i : Fin 3, _) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] _
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => value period
    (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v))), ae_all_iff.2 (fun i ↦ show (value period (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v)) :
        LiftDomain period → Vector3) =ᵐ[liftMeasure period]
          (fun x => f x i • (C i).coefficient x (g x)) by
        rw [coefficientSobolevOperator_value]
        filter_upwards [(C i).operator_ae (value period (coordinateProduct period hq i u v)), (productHq_ae period hq (coordinate 3 i) (coordinate_norm_le 3 i)
            (truncateOperator period q u) (truncateOperator period q v)), hu, hv]
          with x h1 h2 h3 h4
        rw [h1]
        change (C i).coefficient x (value period (productHq period hq (coordinate 3 i) (coordinate_norm_le 3 i)
          (truncateOperator period q u) (truncateOperator period q v)) x) = _
        simp only [h2, value_truncateOperator, h3, h4, map_smul]
        rfl)] with x hx hA
  simp only [Finset.sum_apply] at hx
  exact hx.trans (Finset.sum_congr rfl (fun i _ => hA i))

end EulerCorrectionOperators
