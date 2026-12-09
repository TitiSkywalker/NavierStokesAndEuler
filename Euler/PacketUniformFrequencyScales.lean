module

public import Euler.PacketSourceScaleSequence
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra

@[expose] public section

/-! Uniform frequency separation for polynomial source sizes. These
costs can be placed in the same finite list as the geometric and pressure
costs, so the starting stage is chosen only once. -/

noncomputable section

namespace EulerPacketUniformFrequencyScales

open Real Filter EulerScale EulerPacketSourceScaleBounds
  EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence
open scoped Topology

def parameterEnvelope (J : ℕ) (C c : ℝ) (p q : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  C*((J+n : ℕ) : ℝ)^p*(scaleSequence J X n)^q*
    exp (c*(scaleSequence J X n/((J-1+n : ℕ) : ℝ)^3))

def frequencyCostSpec (A C c : ℝ) (hA : 0 < A) (hC : 0 < C)
    (p q N : ℕ) (θ : ℝ) (hθ : 0 < θ) : CostSpec where
  d := 1
  B := 3
  N := 2
  a := 2
  b := θ
  c := (N : ℝ)*c
  C := A*C^N
  p := p*N
  q := q*N
  d_le_two := by norm_num
  a_nonneg := by norm_num
  a_lt_B := by norm_num
  a_le_N := by norm_num
  b_pos := hθ
  C_pos := mul_pos hA (pow_pos hC N)

theorem guard_of_cost_le J A C c hA hC
    p q N θ hθ X n
    (hcost : (frequencyCostSpec A C c hA hC p q N θ hθ).cost J (scaleSequence J X) n ≤ 1) :
    A*(parameterEnvelope J C c p q X n)^N ≤ (frequency J X n)^θ := by
  rw [(fun J (A C c : ℝ) hA hC
      (p q N : ℕ) θ hθ X n ↦ show (frequencyCostSpec A C c hA hC p q N θ hθ).cost J (scaleSequence J X) n=
        A*(parameterEnvelope J C c p q X n)^N/(frequency J X n)^θ by
      simp only [frequencyCostSpec,CostSpec.cost,monomialCost,parameterEnvelope,
        frequency,mul_pow,← pow_mul,← exp_mul,div_eq_mul_inv,← exp_neg,← exp_nat_mul]
      rw [mul_assoc (A*C^N),mul_assoc (A*C^N)]
      simp only [mul_assoc,← exp_add]
      congr 2
      norm_num only [rpow_ofNat]
      ring_nf)] at hcost
  exact (div_le_one (rpow_pos_of_pos (exp_pos _) θ)).1 hcost

theorem frequency_monotone J (hJ : 2 ≤ J) X (hX : 0 ≤ X) :
    Monotone (frequency J X) := by
  apply monotone_nat_of_le_succ
  intro n
  have hj : (2 : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show 2 ≤ J+n by omega)
  unfold frequency
  apply exp_le_exp.2
  rw [scaleSequence_succ]
  rw [(show ((J+(n+1) : ℕ) : ℝ)=((J+n : ℕ) : ℝ)+1 by push_cast; ring)]
  apply (div_le_div_iff₀ (pow_pos (show (0 : ℝ) < (J+n : ℕ) by linarith only [hj]) 2) (by positivity)).2
  linarith only [(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ ((J+n : ℕ) : ℝ)+1 by positivity) (show ((J+n : ℕ) : ℝ)+1 ≤ ((J+n : ℕ) : ℝ)^2 by linarith only [hj,sq_nonneg (((J+n : ℕ) : ℝ)-2)]) 2) ((show ∀ m, 0 ≤ scaleSequence J X m by
      intro m
      induction m with
      | zero => exact hX
      | succ m ih =>
        rw [scaleSequence_succ]
        exact mul_nonneg (sq_nonneg _) ih) n))]

theorem eventually_all_frequency J (hJ : 2 ≤ J) (P : ℝ → Prop)
    (hP : ∀ᶠ k in atTop, P k) :
    ∀ᶠ X in atTop, ∀ n, P (frequency J X n) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    ((fun hJ ↦ show Tendsto (fun X => frequency J X 0) atTop atTop by
        change Tendsto (fun X => exp (X/(J : ℝ)^2)) atTop atTop
        exact (tendsto_exp_atTop.comp
            ((tendsto_id : Tendsto (fun X => X) atTop atTop).atTop_div_const (pow_pos (show (0 : ℝ) < J by exact_mod_cast (show 0 < J by omega)) 2)))) (by omega)).eventually (eventually_ge_atTop K)] with X hX hf
  intro n
  exact hK _ (hf.trans (frequency_monotone J hJ X hX (Nat.zero_le n)))

end EulerPacketUniformFrequencyScales
