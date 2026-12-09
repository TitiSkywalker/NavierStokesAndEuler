module

public import Euler.SobolevCoefficientPressure
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

/-! Exact resolvent identities for the actual coercive pressure operators on complete Sobolev spaces. -/

noncomputable section

namespace EulerSobolevCoefficientPressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Underlying L² evaluation respects addition of complete Sobolev elements. -/
@[simp]
theorem value_add {q} (u v : SobolevSpace period q) : value period (u + v) = value period u + value period v := rfl

/-- Underlying L² evaluation respects subtraction of complete Sobolev elements. -/
@[simp]
theorem value_sub {q} (u v : SobolevSpace period q) : value period (u - v) = value period u - value period v := rfl

/-- Every actual Sobolev pressure takes values in the closed lifted gradient space. -/
theorem pressureSobolev_mem_gradient {q} {A}
    (K : CoefficientJet period standardDirection q A) κ m c hc
    hpos u :
    value period (pressureSobolevOperator period K κ m c hc hpos u) ∈ gradientSpace period κ m := by
  rw [pressureSobolevOperator_value]
  exact liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos _

/-- The genuine pressure resolvent identity as an equality of Sobolev continuous linear maps. -/
theorem pressure_resolvent {q} {A B}
    (KA : CoefficientJet period standardDirection q A) (KB : CoefficientJet period standardDirection q B)
    κ m c d hc hd
    hA
    hB :
    pressureSobolevOperator period KA κ m c hc hA - pressureSobolevOperator period KB κ m d hd hB =
      (pressureSobolevOperator period KA κ m c hc hA).comp
        ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA).comp
          (pressureSobolevOperator period KB κ m d hd hB)) := by
  apply ContinuousLinearMap.ext
  intro u
  exact (fun {q : ℕ} {A B : SmoothCoefficient period}
      KA KB
      κ m (c d : ℝ) hc hd
      (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
      (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) ↦ show pressureSobolevOperator period KA κ m c hc hA u - pressureSobolevOperator period KB κ m d hd hB u =
        pressureSobolevOperator period KA κ m c hc hA
          ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA)
            (pressureSobolevOperator period KB κ m d hd hB u)) by
      apply value_injective period
      rw [value_sub, pressureSobolevOperator_value period KA κ m c hc hA u,
        pressureSobolevOperator_value period KB κ m d hd hB u,
        pressureSobolevOperator_value period KA κ m c hc hA,
        (fun {q : ℕ} {A B : SmoothCoefficient period}
          (KA : CoefficientJet period standardDirection q A) (KB : CoefficientJet period standardDirection q B)
          u ↦ show value period ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA) u) =
            (B.operator - A.operator) (value period u) by
            change value period (coefficientSobolevOperator period KB u - coefficientSobolevOperator period KA u) = _
            simp only [value_sub, coefficientSobolevOperator_value period KB u, coefficientSobolevOperator_value period KA u]
            rfl) KA KB,
        pressureSobolevOperator_value period KB κ m d hd hB u]
      exact (fun (A B : SmoothCoefficient period) κ m
          (c d : ℝ) hc hd
          hA
          hB f ↦ show A.pressure κ m c hc hA f - B.pressure κ m d hd hB f =
            A.pressure κ m c hc hA ((B.operator - A.operator) (B.pressure κ m d hd hB f)) by
          apply liftedPressure_unique period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA
          · exact (gradientSpace period κ m).sub_mem
                  (liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA f)
                  (liftedPressure_mem period κ m B.coefficient B.measurable B.bound B.norm_bound d hd hB f)
          · have hPA := liftedPressure_equation period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA f
            have hPB := liftedPressure_equation period κ m B.coefficient B.measurable B.bound B.norm_bound d hd hB f
            change gradientProjection period κ m (A.operator (A.pressure κ m c hc hA f)) =
              gradientProjection period κ m f at hPA
            change gradientProjection period κ m (B.operator (B.pressure κ m d hd hB f)) =
              gradientProjection period κ m f at hPB
            change gradientProjection period κ m (A.operator
              (A.pressure κ m c hc hA f - B.pressure κ m d hd hB f)) =
              gradientProjection period κ m ((B.operator - A.operator) (B.pressure κ m d hd hB f))
            simp only [map_sub, sub_apply, hPA, hPB]) A B κ m c d hc hd hA hB (value period u)) KA KB κ m c d hc hd hA hB u

end EulerSobolevCoefficientPressure
