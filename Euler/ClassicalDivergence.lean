module

public import Euler.ClassicalPressureCurl
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Actual smooth representatives of the closed divergence-free space have pointwise lifted divergence zero. -/

noncomputable section

namespace EulerClassicalDivergence

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLiftedWeakDerivative EulerLiftedCurl EulerClassicalPressureCurl
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine smooth representative of a weakly lifted-divergence-free L² field has zero pointwise lifted divergence. -/
theorem divergenceFree_classical_divergence_zero κ m
    u (hu : u ∈ divergenceFreeSpace period κ m)
    g
    (hrep : (u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, (∑ i, (fieldDerivative period (coordinateDirection κ m i) g x) i) = 0 := by
  let φ := fun i y => g y i
  let a := coordinateDirection κ m
  let d := fun i => fieldDerivative period (a i) (φ i)
  let q := fun y => ∑ i, d i y
  have hφ (i : Fin 3) : ∀ y, ContDiff ℝ ∞ (localFieldLift period (φ i) y) :=
    fun y => (EuclideanSpace.proj i : Vector3 →L[ℝ] ℝ).contDiff.comp (hg y)
  have hd (i : Fin 3) : ∀ y, ContDiff ℝ ∞ (localFieldLift period (d i) y) :=
    fieldDerivative_smooth period (a i) (φ i) (hφ i)
  intro x
  calc
    _ = q x := by
      apply sum_congr rfl
      intro i _
      exact (fieldDerivative_linear period (EuclideanSpace.proj i) g hg (a i) x).symm
    _ = 0 := (smooth_eq_zero_of_compact_test_integrals period q (show ∀ y, ContDiff ℝ ∞ (localFieldLift period q y) by
        intro y
        change ContDiff ℝ ∞ (∑ i : Fin 3, localFieldLift period (d i) y ·)
        exact ContDiff.sum (fun i _ => hd i y)) (fun ψ hψc hψ => by
        change (∫ y, (∑ i, d i y) * ψ y ∂liftMeasure period) = 0
        simp_rw [sum_mul]
        rw [integral_finsetSum _ (fun i _ => (fun i ↦ scalar_product_integrable period (d i) ψ (hd i) hψ hψc) i)]
        calc
          _ = ∑ i, -(∫ y, φ i y * fieldDerivative period (a i) ψ y ∂liftMeasure period) := by
            apply sum_congr rfl
            intro i _
            exact scalar_integration_by_parts_test period (a i) (φ i) ψ (hφ i) hψ hψc
          _ = -(∫ y, ∑ i, φ i y * fieldDerivative period (a i) ψ y ∂liftMeasure period) := by
            rw [integral_finsetSum _ (fun i _ => (fun i ↦ scalar_product_integrable period (φ i) (fieldDerivative period (a i) ψ)
                (hφ i) (fieldDerivative_smooth period (a i) ψ hψ) (fieldDerivative_compact period (a i) ψ hψc)) i),sum_neg_distrib]
          _ = 0 := by rw [(show (∫ y, ∑ i, φ i y * fieldDerivative period (a i) ψ y ∂liftMeasure period) = 0 by
              rw [← (weak_divergence_test_integral period κ m hu ψ ⟨hψc,hψ⟩)]
              apply integral_congr_ae
              filter_upwards [hrep] with y hy
              rw [hy,EuclideanSpace.inner_eq_star_dotProduct]
              change (∑ i, g y i * fieldDerivative period (coordinateDirection κ m i) ψ y) =
                ∑ i, g y i * liftedGradient period κ m ψ y i
              simp_rw [liftedGradient_component]),neg_zero])) x

end EulerClassicalDivergence
