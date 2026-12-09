module

public import Euler.VolterraConvolution
public import Euler.SobolevInterpolation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open Real

@[expose] public section

/-! Actual uniform-in-time interpolation and its Cauchy consequence. -/

noncomputable section

namespace EulerSobolevPathInterpolation

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevInterpolation
open scoped Topology

/-- A squared difference estimate transfers the Cauchy property without an unproved interpolation premise. -/
theorem cauchySeq_of_square_bound {E F} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : ℕ → E) (g : ℕ → F) A (hA : 0 ≤ A) (hf : CauchySeq f)
    (h : ∀ m n, ‖g m-g n‖^2 ≤ A*‖f m-f n‖) : CauchySeq g := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 hf (ε^2/(A+1)) (div_pos (sq_pos_of_pos hε) (by linarith) : 0 < ε^2/(A+1))
  refine ⟨N,fun m hm n hn => ?_⟩
  have hs := h m n
  have hp := hN m hm n hn
  rw [dist_eq_norm] at hp ⊢
  have hB : (A+1)*‖f m-f n‖ < ε^2 := by
    linarith only [((lt_div_iff₀ (by linarith : 0 < A+1)).1 hp)]
  have hf0 := norm_nonneg (f m-f n)
  have hg0 := norm_nonneg (g m-g n)
  nlinarith only [h, hε, hN, hm, hn, hs, hp, hB, hf0, hg0]

/-- Linear interpolation bounds transfer to differences using only the two state bounds. -/
theorem clm_difference_square_bound {V W}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : V →L[ℝ] W) (h : ∀ u, ‖A u‖^2 ≤ ‖B u‖*‖u‖)
    M u v (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖A u-A v‖^2 ≤ 2*M*‖B u-B v‖ := by
  have hb := h (u-v)
  rw [map_sub, map_sub] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left ((norm_sub_le u v).trans ((add_le_add hu hv).trans_eq (two_mul M).symm) : ‖u-v‖ ≤ 2*M) (norm_nonneg _)).trans_eq (mul_comm _ _))

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on each actual Sobolev space. -/
local instance interpolationGroup (s : ℕ) : NormedAddCommGroup (SobolevSpace period s) := inferInstance

/-- The inherited real normed space on each actual Sobolev space. -/
local instance interpolationSpace (s : ℕ) : NormedSpace ℝ (SobolevSpace period s) := inferInstance

/-- One actual Sobolev derivative coordinate as a continuous time-path operator. -/
def wordPathOperator {s n : ℕ} (h : n ≤ s) (w : Fin n → Fin 4) (T : ℝ) :
    C(Icc (0 : ℝ) T,SobolevSpace period s) →L[ℝ] C(Icc (0 : ℝ) T,LiftL2 period) :=
  (wordOperator period ⟨⟨n,Nat.lt_succ_of_le h⟩,w⟩).compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- The exact strong-derivative interpolation inequality also controls the uniform time-path norm. -/
theorem wordPath_square_bound {s n} (h : n+2 ≤ s) w i
    T u :
    ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u‖^2 ≤
      ‖wordPathOperator period (by omega : n ≤ s) w T u‖*‖u‖ := by
  let A := ‖wordPathOperator period (by omega : n ≤ s) w T u‖*‖u‖
  have hs := (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg A)).2 (show ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u‖ ≤ sqrt A by
      apply (ContinuousMap.norm_le _ (sqrt_nonneg A)).2
      intro t
      apply le_sqrt_of_sq_le
      exact (word_square_le_parent period h (u t) w i).trans
        (mul_le_mul ((wordPathOperator period (by omega : n ≤ s) w T u).norm_coe_le_norm t)
          (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)))
  rw [sq_sqrt (mul_nonneg
      (norm_nonneg (wordPathOperator period (by omega : n ≤ s) w T u)) (norm_nonneg u) : 0 ≤ A)] at hs
  exact hs

/-- The actual difference interpolation estimate depends only on the two given uniform state bounds. -/
theorem wordPath_difference_square_bound {s n} (h : n+2 ≤ s) w i
    T M u v (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u-
      wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T v‖^2 ≤
      2*M*‖wordPathOperator period (by omega : n ≤ s) w T u-wordPathOperator period (by omega : n ≤ s) w T v‖ := by simp_all [clm_difference_square_bound, wordPath_square_bound]

/-- Uniformly bounded actual Sobolev paths transfer Cauchy control from a parent word to a derivative. -/
theorem wordPath_cauchy_step {s n} (h : n+2 ≤ s) w i
    T M (hM : 0 ≤ M) (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s))
    (hu : ∀ k, ‖u k‖ ≤ M)
    (hw : CauchySeq (fun k => wordPathOperator period (by omega : n ≤ s) w T (u k))) :
    CauchySeq (fun k => wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T (u k)) :=
  cauchySeq_of_square_bound _ _ (2*M) (by positivity) hw
    (fun k l => wordPath_difference_square_bound period h w i T M (u k) (u l) (hu k) (hu l))

end EulerSobolevPathInterpolation
