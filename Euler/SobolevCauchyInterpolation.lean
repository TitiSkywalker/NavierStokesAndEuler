module

public import Euler.SobolevPathInterpolation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
open Filter

@[expose] public section

/-! Uniform Sobolev bounds and actual L² convergence give strong convergence below the top derivative order. -/

noncomputable section

namespace EulerSobolevCauchyInterpolation

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevPathInterpolation
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on the actual Sobolev state space. -/
local instance cauchySobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- The inherited real normed space on the actual Sobolev state space. -/
local instance cauchySobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Every actual derivative coordinate below the top uniformly bounded order is a Cauchy path. -/
theorem wordPath_cauchy_of_value {s} T M (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 : CauchySeq (fun k => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    ∀ (n : ℕ) (hn : n < s) (w : Fin n → Fin 4),
      CauchySeq (fun k => wordPathOperator period hn.le w T (u k)) := by
  intro n
  induction n with
  | zero =>
    intro hn w
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    exact h0
  | succ n ih =>
    intro hn w
    simpa [Fin.cons_self_tail] using (wordPath_cauchy_step period (by omega : n+2 ≤ s) (Fin.tail w) (w 0) T M hM u hu
        (ih (by omega) (Fin.tail w)))

/-- The complete Sobolev time path expressed by its finitely many literal coordinate paths. -/
def pathCoordinates (q : ℕ) (T : ℝ) :
    C(Icc (0 : ℝ) T,SobolevSpace period q) →L[ℝ]
      (SobolevWord q → C(Icc (0 : ℝ) T,LiftL2 period)) :=
  ContinuousLinearMap.pi (fun w => wordPathOperator period (Nat.le_of_lt_succ w.1.isLt) w.2 T)

/-- A uniformly bounded actual Sobolev sequence that is Cauchy in L² is Cauchy at every strictly lower Sobolev order, uniformly in time. -/
theorem cauchy_restrict_of_value {s q} (hq : q < s) T M (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 : CauchySeq (fun k => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    CauchySeq (fun k => (restrictOperator period hq.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k)) := by
  apply (fun q T
      u
      (hu : ∀ w : SobolevWord q, CauchySeq (fun k => pathCoordinates period q T (u k) w)) ↦ show CauchySeq u by
      apply ((AddMonoidHomClass.isometry_of_norm _ ((fun q T u ↦ show ‖pathCoordinates period q T u‖ = ‖u‖ by
          apply le_antisymm
          · apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
            intro w
            apply (ContinuousMap.norm_le _ (norm_nonneg u)).2
            intro t
            exact (word_norm_le period (u t) w).trans (u.norm_coe_le_norm t)
          · apply (ContinuousMap.norm_le u (norm_nonneg (pathCoordinates period q T u))).2
            intro t
            change ‖(u t).val‖ ≤ _
            apply (pi_norm_le_iff_of_nonneg (norm_nonneg (pathCoordinates period q T u))).2
            intro w
            exact ((pathCoordinates period q T u w).norm_coe_le_norm t).trans
              (norm_le_pi_norm (pathCoordinates period q T u) w)) q T) : Isometry (pathCoordinates period q T)).isUniformInducing.cauchy_map_iff (F := map u atTop)).1
      simpa [CauchySeq,map_map,Function.comp_def] using (show CauchySeq (fun k => pathCoordinates period q T (u k)) by
          unfold CauchySeq
          apply (cauchy_pi_iff' (fun _ => C(Icc (0 : ℝ) T,LiftL2 period))).2
          intro w
          simpa [CauchySeq,map_map,Function.comp_def] using hu w)) q T
  intro w
  exact wordPath_cauchy_of_value period T M hM u hu h0 w.1.val
    ((Nat.le_of_lt_succ w.1.isLt).trans_lt hq) w.2

/-- Completeness produces the actual strong lower-order Sobolev limit from those concrete bounds. -/
theorem exists_limit_restrict_of_value {s q} (hq : q < s) T M (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 : CauchySeq (fun k => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    ∃ v,
      Tendsto (fun k => (restrictOperator period hq.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))
        atTop (𝓝 v) :=
  cauchySeq_tendsto_of_complete (cauchy_restrict_of_value period hq T M hM u hu h0)

end EulerSobolevCauchyInterpolation
