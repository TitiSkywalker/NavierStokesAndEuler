module

public import Euler.SobolevCauchyInterpolation
public import Euler.SobolevPathLimits
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
public import Euler.ViscosityCauchy
open Filter

@[expose] public section

/-! Strong lower-Sobolev compactness of an actual uniformly bounded correction family. -/

noncomputable section

namespace EulerCorrectionFamilyCompactness

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerQuadraticSource EulerCorrectionStabilityBudget EulerViscosityCauchy
  EulerSobolevCauchyInterpolation EulerSobolevPathLimits
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev normed-group instance for family compactness. -/
local instance familySobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance for family compactness. -/
local instance familySobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual one-order restriction equals the original truncation map. -/
theorem restrict_eq_truncate q : restrictOperator period (Nat.le_succ q)=truncateOperator period q := by aesop

/-- Genuine uniformly bounded correction solutions with Cauchy viscosities have an actual strong lower-Sobolev limit with the original trace and divergence constraint. -/
theorem exists_correction_family_limit {q} hq T hT
    D (B : StabilityBudget period hT D)
    ν (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (hνc : CauchySeq ν)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) M (huM : ∀ n, ‖u n‖ ≤ M)
    (hu0 : ∀ n, u n ⟨0,le_rfl,hT⟩=0)
    (hu : ∀ n t, u n t = quadraticDuhamel period (ν n) (hν n) hT le_rfl (D.coefficients period hq) 0 (u n) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e,
      Tendsto (fun n => (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
        atTop (𝓝 e) ∧
      e ⟨0,le_rfl,hT⟩=0 ∧ (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧ ‖e‖ ≤ M := by
  have hB := correction_family_cauchy period hq T hT D B ν hν hν1 hνc u M huM hu hz hud
  simpa only [restrict_eq_truncate period q] using ((fun {s q : ℕ} (hqs : q < s)
      κ m (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) M
      (huM : ∀ n, ‖u n‖ ≤ M) (hu0 : ∀ n, u n ⟨0,le_rfl,hT⟩=0)
      (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period κ m)
      (hB : CauchySeq (fun n => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))) ↦ show ∃ e,
      Tendsto (fun n => (restrictOperator period hqs.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      atTop (𝓝 e) ∧
      e ⟨0,le_rfl,hT⟩=0 ∧ (∀ t, value period (e t) ∈ divergenceFreeSpace period κ m) ∧ ‖e‖ ≤ M by
         obtain ⟨e,hA⟩ := exists_limit_restrict_of_value period hqs T M ((norm_nonneg (u 0)).trans (huM 0) : 0 ≤ M) u huM hB
         let ul := fun n => (restrictOperator period hqs.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n)
         exact ⟨e,hA,(limit_zero_trace period T ⟨0,le_rfl,hT⟩ ul e hA (fun n => by
             change restrictOperator period hqs.le (u n ⟨0,le_rfl,hT⟩)=0
             simp only [hu0 n, map_zero]) : e ⟨0,le_rfl,hT⟩=0),(limit_divergenceFree period T κ m ul e hA hud : ∀ t, value period (e t) ∈ divergenceFreeSpace period κ m),limit_norm_bound period T M ul e hA (fun n ↦ ((restrict_path_norm period hqs.le T (u n)).trans (huM n) : ‖ul n‖ ≤ M))⟩) (Nat.lt_succ_self q) D.κ D.direction u M huM hu0 hud hB)

end EulerCorrectionFamilyCompactness
