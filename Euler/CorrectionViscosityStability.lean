module

public import Euler.CorrectionStabilityBudget
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! Genuine finite-interval Lipschitz comparison of actual correction solutions at different viscosities. -/

noncomputable section

namespace EulerCorrectionViscosityStability

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerCylinderSobolevSpace EulerCorrectionOperators EulerQuadraticSource EulerVolterraConvolution
  EulerSobolevHeat EulerCorrectionDifferencePDE EulerCorrectionDifferenceMetric EulerCorrectionStabilityConstants
  EulerCorrectionStabilityBudget EulerSquaredMetricStability EulerMetricEnergyEvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The existing Sobolev normed-group instance for the actual viscosity comparison. -/
local instance comparisonSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The existing real Sobolev module instance for the actual viscosity comparison. -/
local instance comparisonSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Two actual zero-initial correction mild solutions obey a pointwise L² Lipschitz estimate in viscosity.
The differential energy inequality is derived from their literal equations and the actual spatial cancellations. -/
theorem correction_viscosity_pointwise {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (ν μ : ℝ) (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1)
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (R : ℝ)
    (huR : ‖u‖ ≤ R) (hvR : ‖v‖ ≤ R)
    (hu : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl (D.coefficients period hq) 0 u t)
    (hv : ∀ t, v t = quadraticDuhamel period μ hμ hT le_rfl (D.coefficients period hq) 0 v t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∀ t, ‖value period (u t)-value period (v t)‖ ≤ B.comparisonConstant period R*|ν-μ| := by
  let K := fun s : ℝ => (B.metric (projIcc 0 T hT s)).operator
  let e := fun s : ℝ => value period (extendPath T hT u s)-value period (extendPath T hT v s)
  let E := fun s : ℝ => ⟪K s (e s),e s⟫_ℝ
  have hec : Continuous e := ((valueOperator period (q+1)).continuous.comp (extendPath_continuous T hT u)).sub
    ((valueOperator period (q+1)).continuous.comp (extendPath_continuous T hT v))
  have hKv (t : Icc (0 : ℝ) T) : K t.val=(B.metric t).operator := by
    simp only [K,projIcc_of_mem hT t.property]
  have hev (t : Icc (0 : ℝ) T) : e t.val=value period (u t-v t) := by
    change value period (u (projIcc 0 T hT t.val))-value period (v (projIcc 0 T hT t.val))=_
    simp only [projIcc_of_mem hT t.property]
    rfl
  intro t
  have hc : B.c^2*‖value period (u t-v t)‖^2 ≤ E t.val := by
    change _ ≤ ⟪K t.val (e t.val),e t.val⟫_ℝ
    simp only [hKv t, hev t]
    exact coefficientOperator_coercive (B.metric t).coefficient (B.metric t).measurable
      (B.metric t).bound (B.metric t).norm_bound (B.c^2) (B.coercive t) _
  let P := defectConstant B.bound R*T*Real.exp (B.growth period R*T)
  have hsqrt := Real.sq_sqrt (mul_nonneg (mul_nonneg (sq_nonneg _) hT) (Real.exp_pos _).le : 0 ≤ P)
  have heB : E t.val ≤ P*|ν-μ|^2 := ((linear_growth_bound E (deriv E) (B.growth period R)
      (defectConstant B.bound R*|ν-μ|^2) T (B.growth_nonneg period R ((norm_nonneg u).trans huR : 0 ≤ R))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hT (((B.continuous.comp continuous_projIcc : Continuous K).clm_apply hec).inner (𝕜 := ℝ) hec : Continuous E).continuousOn (show E 0 ≤ 0 by
          have hu0 := hu ⟨0,le_rfl,hT⟩
          have hv0 := hv ⟨0,le_rfl,hT⟩
          simp only [quadraticDuhamel,mul_zero,Real.toNNReal_zero,heatOperator_zero,
            intervalIntegral.integral_same] at hu0 hv0
          simp only [E,(show e 0=0 by rw [hev ⟨0,le_rfl,hT⟩,hu0,hv0,sub_self]; rfl),map_zero,inner_zero_left,le_refl]) (fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦ show HasDerivAt E (deriv E t) t by
          let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
          exact (metric_energy_hasDerivAt K e t (extendPath T hT B.derivative t)
              (differenceRhs period D hq ν μ τ (u τ) (v τ)) (B.hasDeriv t ht) (correction_difference_hasDerivAt period hq ν μ hν hμ T hT D u v hu hv t ht) (show ∀ a b, ⟪K t a,b⟫_ℝ=⟪a,K t b⟫_ℝ by
                  rw [hKv τ]
                  exact coefficientOperator_inner_swap (B.metric τ).coefficient (B.metric τ).measurable
                    (B.metric τ).bound (B.metric τ).norm_bound (B.symmetric τ))).differentiableAt.hasDerivAt) (fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦ show deriv E t ≤ B.growth period R*E t+defectConstant B.bound R*|ν-μ|^2 by
          let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
          exact difference_metric_deriv_bound period D hq τ (u τ) (v τ) (B.metric τ) K e t ν μ
            B.c B.bound B.first B.time B.linear B.quadratic ‖D.approximation‖ R (extendPath T hT B.derivative t)
            B.c_pos hν.le hν1 (hKv τ) (hev τ) (B.hasDeriv t ht) (correction_difference_hasDerivAt period hq ν μ hν hμ T hT D u v hu hv t ht) (B.bound_le τ) (B.first_le τ) (show ‖extendPath T hT B.derivative t‖ ≤ B.time by
                change ‖B.derivative (projIcc 0 T hT t)‖ ≤ _
                exact B.time_le _)
            (B.linear_le τ) (B.quadratic_le τ) (D.approximation.norm_coe_le_norm τ)
            ((u.norm_coe_le_norm τ).trans huR) ((v.norm_coe_le_norm τ).trans hvR)
            (B.symmetric τ) (B.coercive τ) (B.inverse τ) (hz τ) (hud τ) (hvd τ))) t.val t.property).trans_eq (by dsimp [P]; ring)
  change ‖value period (u t-v t)‖ ≤ B.comparisonConstant period R*|ν-μ|
  exact ((le_div_iff₀ B.c_pos).2 (by linarith only [(show B.c*‖value period (u t-v t)‖ ≤ Real.sqrt P*|ν-μ| by
      have hleft := mul_nonneg B.c_pos.le (norm_nonneg (value period (u t-v t)))
      have hright := mul_nonneg (Real.sqrt_nonneg P) (abs_nonneg (ν-μ))
      nlinarith)]) : ‖value period (u t-v t)‖ ≤ (Real.sqrt P*|ν-μ|)/B.c).trans_eq (by unfold StabilityBudget.comparisonConstant; dsimp [P]; ring)

end EulerCorrectionViscosityStability
