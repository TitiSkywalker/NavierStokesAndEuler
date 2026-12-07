module

public import NavierStokes.WholeDomainBaseBounds
public import NavierStokes.WholeDomainPrefixBounds
public import NavierStokes.SharpParticularStageBounds
public import NavierStokes.WholeDomainInitializationBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Classical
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
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast

@[expose] public section

noncomputable section

namespace NavierStokes.WholeDomainStageBounds

open Set Function Filter ProblemStatement PhysicalWaveSum SharpGluedStageBounds
open CorrectionInitialization.ActualPrimary ActualCandidateAssembly
open scoped Topology ContDiff BigOperators

private theorem commonDomain_subset (B N0 : ℕ) :
    CutStageEstimates.physicalSublevel h (commonQ B N0) ⊆ ActualCandidateConstruction.physicalDomain B N0 :=
  fun _ hw => ⟨hw.1,hw.2.trans (commonQ_lt_original B N0)⟩

private theorem physicalLoss_mono {k m : ℕ} (hkm : k ≤ m) :
    SharpPhysicalCarrier.physicalLoss h k ≤ SharpPhysicalCarrier.physicalLoss h m := by
  have hk : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  unfold SharpPhysicalCarrier.physicalLoss SharpPhysicalCarrier.derivativeCost
  nlinarith [outgoing.data.h_pos]

private theorem finite_log_bounds (B N0 m : ℕ) (F : ℕ → SpaceTime → ℝ) (e : ℝ)
    (hF : ∀ k ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∃ P : ℕ,
      ∀ w ∈ CutStageEstimates.physicalSublevel h (commonQ B N0),
      F k w ≤ C * physicalQ h w ^ e * (1+|Real.log (physicalQ h w)|)^P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ P : ℕ, ∀ k ≤ m,
      ∀ w ∈ CutStageEstimates.physicalSublevel h (commonQ B N0),
      F k w ≤ C * physicalQ h w ^ e * (1+|Real.log (physicalQ h w)|)^P := by
  choose C hC P hb using fun k : Fin (m+1) => hF k.val (by omega)
  refine ⟨∑ k, C k,Finset.sum_nonneg (fun k _ => hC k),∑ k, P k,?_⟩
  intro k hk w hw
  let i : Fin (m+1) := ⟨k,by omega⟩
  have hq := (physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hw.1).le
  have hL : 1 ≤ 1+|Real.log (physicalQ h w)| := by linarith [abs_nonneg (Real.log (physicalQ h w))]
  have hP : P i ≤ ∑ t, P t := Finset.single_le_sum (fun t _ => Nat.zero_le (P t)) (Finset.mem_univ i)
  have hCi : C i ≤ ∑ t, C t := Finset.single_le_sum (fun t _ => hC t) (Finset.mem_univ i)
  exact (hb i w hw).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL hP) (mul_nonneg (hC i) (Real.rpow_nonneg hq _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg hq _))
      (pow_nonneg (by linarith) _)))

private theorem finite_power_bounds (B N0 m : ℕ) (F : ℕ → SpaceTime → ℝ) (e : ℝ)
    (hF : ∀ k ≤ m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ CutStageEstimates.physicalSublevel h (commonQ B N0),
      F k w ≤ C * physicalQ h w ^ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m,
      ∀ w ∈ CutStageEstimates.physicalSublevel h (commonQ B N0),
      F k w ≤ C * physicalQ h w ^ e := by
  choose C hC hb using fun k : Fin (m+1) => hF k.val (by omega)
  refine ⟨∑ k, C k,Finset.sum_nonneg (fun k _ => hC k),?_⟩
  intro k hk w hw
  let i : Fin (m+1) := ⟨k,by omega⟩
  exact (hb i w hw).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun t _ => hC t) (Finset.mem_univ i))
    (Real.rpow_nonneg (physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hw.1).le _))

end NavierStokes.WholeDomainStageBounds
