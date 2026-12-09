module

public import Euler.CorrectionViscosityStability
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! Genuine Cauchy convergence of uniformly bounded nonlinear viscous corrections in continuous cylinder L². -/

noncomputable section

namespace EulerViscosityCauchy

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerQuadraticSource EulerCorrectionStabilityBudget EulerCorrectionViscosityStability
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine continuous L² path underlying a finite-Sobolev correction path. -/
def valuePath {q : ℕ} (T : ℝ) (u : C(Icc (0 : ℝ) T,SobolevSpace period q)) :
    C(Icc (0 : ℝ) T,LiftL2 period) :=
  (valueOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) u

/-- Every actual uniformly Sobolev-bounded correction family with Cauchy viscosities is Cauchy in continuous cylinder L².
Both the nonlinear difference equation and its metric estimate are proved internally. -/
theorem correction_family_cauchy {q} hq T hT
    D (B : StabilityBudget period hT D)
    ν (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (hνc : CauchySeq ν)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) R
    (huR : ∀ n, ‖u n‖ ≤ R)
    (hu : ∀ n t, u n t = quadraticDuhamel period (ν n) (hν n) hT le_rfl (D.coefficients period hq) 0 (u n) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) :
    CauchySeq (fun n => valuePath period T (u n)) := by
  apply (fun {X : Type} [NormedAddCommGroup X]
      (u : ℕ → X) a C (hC : 0 ≤ C) (ha : CauchySeq a)
      (hA : ∀ m n, ‖u m-u n‖ ≤ C*|a m-a n|) ↦ show CauchySeq u by
      apply Metric.cauchySeq_iff.2
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 ha (ε/(C+1)) (div_pos hε (by linarith) : 0 < ε/(C+1))
      refine ⟨N,fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      exact (hA m n).trans_lt ((mul_le_mul_of_nonneg_left (show |a m-a n| < ε/(C+1) by simpa [Real.dist_eq] using hN m hm n hn).le hC).trans_lt (show C*(ε/(C+1)) < ε by
          calc
            C*(ε/(C+1)) = (C/(C+1))*ε := by ring
            _ < 1*ε := (mul_lt_mul_of_pos_right ((div_lt_one (by linarith : 0 < C+1)).2 (by linarith) : C/(C+1) < 1) hε)
            _ = ε := one_mul ε))) _ ν (B.comparisonConstant period R) (B.comparisonConstant_nonneg period R) hνc
  intro m n
  exact (fun {q : ℕ} hq T hT
      D (B : StabilityBudget period hT D)
      (ν μ : ℝ) hν hμ (hν1 : ν ≤ 1)
      (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) R
      (huR : ‖u‖ ≤ R) (hvR : ‖v‖ ≤ R)
      (hu : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl (D.coefficients period hq) 0 u t)
      (hv : ∀ t, v t = quadraticDuhamel period μ hμ hT le_rfl (D.coefficients period hq) 0 v t)
      (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
      (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction)
      (hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction) ↦ show ‖valuePath period T u-valuePath period T v‖ ≤ B.comparisonConstant period R*|ν-μ| by
      apply (ContinuousMap.norm_le _ (mul_nonneg (B.comparisonConstant_nonneg period R) (abs_nonneg _))).2
      exact correction_viscosity_pointwise period hq T hT D B ν μ hν hμ hν1 u v R huR hvR hu hv hz hud hvd) hq T hT D B (ν m) (ν n) (hν m) (hν n) (hν1 m)
    (u m) (u n) R (huR m) (huR n) (hu m) (hu n) hz (hud m) (hud n)

end EulerViscosityCauchy
