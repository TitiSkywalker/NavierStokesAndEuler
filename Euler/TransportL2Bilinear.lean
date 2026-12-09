module

public import Euler.SobolevMetricTransport
public import Euler.SobolevTransportCommutator
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Genuine transport as a bounded bilinear map from Sobolev velocity and an H¹ transported field into L². -/

noncomputable section

namespace EulerTransportL2Bilinear

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMetricTransport EulerTransportDerivatives EulerSobolevL2Product EulerSobolevTransport
  EulerFunctionalVelocity EulerH6Nonlinear EulerSobolevMetricTransport
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual product of a bounded Sobolev velocity with the genuine first derivatives of an H¹ field. -/
def transportL2Bilinear {q : ℕ} (hq : 3 ≤ q) (L : Fin 4 → Vector3 →L[ℝ] ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 1 →L[ℝ] LiftL2 period :=
  ∑ i, (scalarProductBilinear period hq (L i)).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period q)) ((valueOperator period 0).comp (derivativeOperator period 0 i))

/-- Transport is the sum of its four literal scalar-times-derivative L² products. -/
theorem transportL2Bilinear_apply {q} hq L
    (u : SobolevSpace period q) e :
    transportL2Bilinear period hq L u e = ∑ i,
      scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e)) := by aesop

/-- On the actual lifted velocity coefficients, this is exactly the operator used in metric transport cancellation. -/
theorem transportL2Bilinear_eq_metric {q} hq κ m
    (u : SobolevSpace period q) e :
    transportL2Bilinear period hq (velocityComponents κ m) u e = transportOperator period hq κ m u e := by aesop

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The bilinear L² transport agrees almost everywhere with the actual classical directional transport. -/
theorem transportL2Bilinear_ae {q} hq L
    (u : SobolevSpace period q) e f g
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (he : (value period e : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (transportL2Bilinear period hq L u e : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      transportField period 3 (velocityMap L ∘ f) g := by
  rw [transportL2Bilinear_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i =>
    scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e))), ae_all_iff.2 (fun i ↦ show (scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e)) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
        (fun x => L i (f x) • fieldDerivative period (standardDirection i) g x) by
        filter_upwards [scalarProduct_ae period hq (L i) u (value period (derivativeOperator period 0 i e)), hu, (EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
            (value period e) (value period (derivativeOperator period 0 i e)) g he hg
            (derivativeOperator_hasDerivAt period i e))]
          with x hx hux hdx
        exact hx.trans (by rw [hux,hdx]))]
    with x hx hA
  simp [Finset.sum_apply] at hx
  change _ = ∑ i, L i (f x) • fieldDerivative period (standardDirection i) g x
  exact hx.trans (Finset.sum_congr rfl (fun i _ => hA i))

end EulerTransportL2Bilinear
