module

public import Euler.ClassicalDivergence
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
open Finset

@[expose] public section

/-! Classical lifted divergence zero implies membership in the actual closed L² constraint space. -/

noncomputable section

namespace EulerCylinderClassicalSolenoidal

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerLiftedWeakDerivative
  EulerClassicalPressureCurl EulerLiftedCurl
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

theorem mem_of_classical κ m (u : LiftL2 P)
    f
    (hrep : (u : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x))
    (hdiv : ∀ x, (∑ i, (fieldDerivative P (coordinateDirection κ m i) f x) i) = 0) :
    u ∈ divergenceFreeSpace P κ m := by
  apply (fun κ m u
      (h : ∀ φ : LiftDomain P → ℝ,
        (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift P φ x)) →
        (∫ x, inner ℝ (liftedGradient P κ m φ x) (u x) ∂liftMeasure P) = 0) ↦ show u ∈ divergenceFreeSpace P κ m by
      let K := (innerSL ℝ u).ker
      intro g hg'
      rw [real_inner_comm]
      exact ((Submodule.topologicalClosure_minimal _ (show Submodule.span ℝ {g : LiftL2 P | ∃ φ,
          (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift P φ x)) ∧
          g =ᵐ[liftMeasure P] liftedGradient P κ m φ} ≤ K by
            apply Submodule.span_le.2
            rintro g ⟨φ,hφ,hgφ⟩
            change inner ℝ u g = 0
            rw [real_inner_comm,L2.inner_def]
            calc
              _ = ∫ x, inner ℝ (liftedGradient P κ m φ x) (u x) ∂liftMeasure P := by
                apply integral_congr_ae
                filter_upwards [hgφ] with x hx
                rw [hx]
              _ = 0 := h φ hφ) (innerSL ℝ u).isClosed_ker) : gradientSpace P κ m ≤ K) hg') κ m u
  intro ψ hψ
  let fi := fun i x => f x i
  let di := fun i => fieldDerivative P (coordinateDirection κ m i) (fi i)
  have hfi (i : Fin 3) : ∀ x, ContDiff ℝ ∞ (localFieldLift P (fi i) x) :=
    fun x => (EuclideanSpace.proj i : Vector3 →L[ℝ] ℝ).contDiff.comp (hf x)
  calc
    _ = ∫ x, ∑ i, fi i x * fieldDerivative P (coordinateDirection κ m i) ψ x
        ∂liftMeasure P := by
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      rw [hx,EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ i, f x i * liftedGradient P κ m ψ x i) = _
      simp_rw [liftedGradient_component]
      rfl
    _ = ∑ i, ∫ x, fi i x * fieldDerivative P (coordinateDirection κ m i) ψ x
        ∂liftMeasure P := integral_finsetSum _ (fun i _ => (fun i ↦ scalar_product_integrable P (fi i)
            (fieldDerivative P (coordinateDirection κ m i) ψ) (hfi i)
            (fieldDerivative_smooth P (coordinateDirection κ m i) ψ hψ.2)
            (fieldDerivative_compact P (coordinateDirection κ m i) ψ hψ.1)) i)
    _ = -(∑ i, ∫ x, di i x * ψ x ∂liftMeasure P) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      have hi := scalar_integration_by_parts_test P (coordinateDirection κ m i) (fi i) ψ
        (hfi i) hψ.2 hψ.1
      change (∫ x, fi i x * fieldDerivative P (coordinateDirection κ m i) ψ x ∂liftMeasure P) =
        -(∫ x, fieldDerivative P (coordinateDirection κ m i) (fi i) x * ψ x ∂liftMeasure P)
      linarith
    _ = -(∫ x, ∑ i, di i x * ψ x ∂liftMeasure P) := by
      rw [integral_finsetSum _ (fun i _ => (fun i ↦ (scalar_product_integrable P (di i) ψ ((fun i ↦ (fieldDerivative_smooth P (coordinateDirection κ m i) (fi i) (hfi i) : ∀ x, ContDiff ℝ ∞ (localFieldLift P (di i) x))) i) hψ.2 hψ.1)) i)]
    _ = 0 := by
      rw [(show (fun x => ∑ i, di i x * ψ x) = 0 by
          funext x
          rw [← sum_mul,(fun x ↦ show (∑ i, di i x) = 0 by
              calc
                _ = ∑ i, (fieldDerivative P (coordinateDirection κ m i) f x) i := by
                  apply sum_congr rfl
                  intro i _
                  exact fieldDerivative_linear P (EuclideanSpace.proj i) f hf (coordinateDirection κ m i) x
                _ = 0 := hdiv x) x,zero_mul]
          rfl)]
      change -(∫ _, (0 : ℝ) ∂liftMeasure P) = 0
      rw [integral_zero,neg_zero]

end EulerCylinderClassicalSolenoidal
