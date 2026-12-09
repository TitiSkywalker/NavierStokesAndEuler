module

public import Euler.QuadraticHeatLocal
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
open Real

@[expose] public section

/-! A uniform positive restart time for bounded data in the actual viscous Sobolev equation. -/

noncomputable section

namespace EulerUniformHeatLocal

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerQuadraticSource
open scoped Topology

/-- A translated compact time window inside the prescribed coefficient interval. -/
def timeWindow {S : ℝ} (a T : ℝ) (ha : 0 ≤ a) (haT : a+T ≤ S) :
    C(Icc (0 : ℝ) T, Icc (0 : ℝ) S) where
  toFun t := ⟨a+t.val, by linarith [t.property.1], by linarith [t.property.2]⟩
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _

variable (period : ℝ) [Fact (0 < period)]

/-- Uniformly bounded initial Sobolev data have genuine local solutions on every time window of one fixed positive length.
The length depends only on the compact coefficient bounds and the data bound, not on the restart time or state. -/
theorem exists_uniform_restart_time q ν hν S (hS : 0 < S)
    R (hR : 0 ≤ R)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q)) :
    ∃ δ, 0 < δ ∧ δ ≤ S ∧
      ∀ (a T : ℝ) (ha : 0 ≤ a) (hT : 0 ≤ T) (haT : a+T ≤ S), T ≤ δ →
        ∀ u₀, ‖u₀‖ ≤ R →
          ∃ u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
            ‖u‖ ≤ R+1 ∧ u ⟨0, le_rfl, hT⟩ = u₀ ∧
            ∀ t, u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
              ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
                (C.apply (timeWindow a T ha haT (projIcc 0 T hT (t.val-r)))
                  (u (projIcc 0 T hT (t.val-r)))) := by
  have hR1 : 0 ≤ R+1 := by linarith
  obtain ⟨δ, hδ, hδS, hb, hl⟩ := exists_positive_time_budget ν
    (C.ballBound (R+1)) (C.ballLipschitz (R+1)) 1 S (by norm_num) hS
  refine ⟨δ, hδ, hδS, ?_⟩
  intro a T ha hT haT hTδ u₀ hu₀
  let D := C.comp (timeWindow a T ha haT)
  have hA := (fun (ν s t : ℝ) (hst : s ≤ t) ↦ show s + 2 * parabolicConstant ν * sqrt s ≤ t + 2 * parabolicConstant ν * sqrt t by
      have hC := parabolicConstant_nonneg ν
      have hD := sqrt_le_sqrt hst
      nlinarith only [hν, hb, hl, hst, hC, hD]) ν T δ hTδ
  have hM := C.ballBound_nonneg (R+1) hR1
  have hL := C.ballLipschitz_nonneg (R+1) hR1
  obtain ⟨u, hu, hB⟩ := exists_viscous_mild_solution period q ν hν T hT u₀ D.apply D.continuous
    (R+1) (C.ballBound (R+1)) (C.ballLipschitz (R+1)) hR1 hM hL
    (fun t x hx => C.apply_bound (R+1) hR1 (timeWindow a T ha haT t) x hx)
    (fun t x y hx hy => C.apply_sub_bound (R+1) hR1 (timeWindow a T ha haT t) x y hx hy)
    (show ‖u₀‖ + (T+2*parabolicConstant ν*sqrt T)*C.ballBound (R+1) ≤ R+1 by
        have hh := mul_le_mul_of_nonneg_right hA hM
        linarith) ((mul_le_mul_of_nonneg_right hA hL).trans_lt hl : (T+2*parabolicConstant ν*sqrt T)*C.ballLipschitz (R+1) < 1)
  refine ⟨u, hu, ?_, hB⟩
  simpa [mul_zero, toNNReal_zero, heatOperator_zero, intervalIntegral.integral_same, add_zero] using (hB ⟨0, le_rfl, hT⟩)

end EulerUniformHeatLocal
