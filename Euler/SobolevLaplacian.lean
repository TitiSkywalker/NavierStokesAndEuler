module

public import Euler.SobolevHeatGenerator
public import Euler.SobolevMetricTransport
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Euler.SobolevRestriction
open Fin

@[expose] public section

/-! The genuine commuting coordinate derivatives and bounded Laplacian on the complete Sobolev scale. -/

noncomputable section

namespace EulerSobolevLaplacian

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerMollifierRepresentative EulerPressureSpatialRegularity EulerSpatialSobolevInverse EulerTransportDerivatives
open scoped Topology ContDiff ENNReal NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine Sobolev coordinate derivative agrees with every smooth representative's classical derivative. -/
theorem derivative_value_ae {q} i u
    g
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (derivativeOperator period q i u) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      fieldDerivative period (standardDirection i) g :=
  EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
    (value period u) (value period (derivativeOperator period q i u)) g hu hg
    (derivativeOperator_hasDerivAt period i u)

/-- Strong coordinate derivatives commute for every actual finite Sobolev field, by genuine smooth density. -/
theorem derivative_commute {q} i j (u : SobolevSpace period (q+2)) :
    derivativeOperator period q i (derivativeOperator period (q+1) j u) =
      derivativeOperator period q j (derivativeOperator period (q+1) i u) := by
  let A := (derivativeOperator period q i).comp (derivativeOperator period (q+1) j)
  let B := (derivativeOperator period q j).comp (derivativeOperator period (q+1) i)
  have hA := A.continuous.continuousAt.tendsto.comp (sobolevMollifier_tendsto period u)
  change Filter.Tendsto (fun n => A (sobolevMollifier period (q+2) n u)) Filter.atTop (𝓝 (A u)) at hA
  rw [(show (fun n => A (sobolevMollifier period (q+2) n u)) =
      fun n => B (sobolevMollifier period (q+2) n u) by
      funext n
      exact (fun {q : ℕ} (i j : Fin 4) u
        g
        (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
        (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) ↦ show derivativeOperator period q i (derivativeOperator period (q+1) j u) =
          derivativeOperator period q j (derivativeOperator period (q+1) i u) by
          apply value_injective period
          apply Lp.ext
          filter_upwards [(derivative_value_ae period i (derivativeOperator period (q+1) j u)
              (fieldDerivative period (standardDirection j) g) (derivative_value_ae period j u g hu hg)
              (fieldDerivative_smooth period (standardDirection j) g hg)), (derivative_value_ae period j (derivativeOperator period (q+1) i u)
              (fieldDerivative period (standardDirection i) g) (derivative_value_ae period i u g hu hg)
              (fieldDerivative_smooth period (standardDirection i) g hg))] with x hix hjx
          simp only [hix, hjx]
          exact EulerLiftedCurl.fieldDerivatives_commute period (standardDirection i) (standardDirection j) g hg x) i j (sobolevMollifier period (q+2) n u)
        (smoothMollifier period n (value period u)) (sobolevMollifier_representative period n u)
        (smoothMollifier_smooth period n (value period u)))] at hA
  apply tendsto_nhds_unique hA (B.continuous.continuousAt.tendsto.comp (sobolevMollifier_tendsto period u))

/-- The actual Laplacian as a bounded map H^(q+2)→Hq. -/
def laplacianOperator (q : ℕ) : SobolevSpace period (q+2) →L[ℝ] SobolevSpace period q :=
  ∑ i, (derivativeOperator period q i).comp (derivativeOperator period (q+1) i)

/-- The bounded Laplacian is the sum of the genuine pure second derivatives. -/
theorem laplacianOperator_apply {q} u :
    laplacianOperator period q u = ∑ i,
      derivativeOperator period q i (derivativeOperator period (q+1) i u) := by aesop

/-- Its L² field is exactly the previously proved actual Laplacian evaluation. -/
theorem laplacianOperator_value {q} u :
    value period (laplacianOperator period q u) = laplacianEvaluation period (q+2) (by omega) u := by
  rw [laplacianOperator_apply, laplacianEvaluation_apply]
  change (valueOperator period q) (∑ i : Fin 4, _) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change u.val ⟨⟨2, _⟩, snoc (snoc elim0 i) i⟩ = u.val ⟨⟨2, _⟩, fun _ => i⟩
  rw [(show snoc (snoc (elim0 : Fin 0 → Fin 4) i) i = (fun _ => i) by
      funext j
      fin_cases j <;> rfl)]

/-- The actual Laplacian commutes with every coordinate derivative. -/
theorem laplacian_derivative {q} i (u : SobolevSpace period (q+3)) :
    laplacianOperator period q (derivativeOperator period (q+2) i u) =
      derivativeOperator period q i (laplacianOperator period (q+1) u) := by
  rw [laplacianOperator_apply, laplacianOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [derivative_commute period j i u, derivative_commute period j i (derivativeOperator period (q+2) j u)]

end EulerSobolevLaplacian
