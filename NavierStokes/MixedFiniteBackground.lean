module

public import NavierStokes.MixedCandidateAssembly
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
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
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.PhysicalParticularWave

@[expose] public section

/-!
# Finite background bounds from the raw increments

The raw-stage interface starts at index one. A bound for the actual
initialized stage is therefore kept explicit. Together with the raw
increment bounds it controls every finite prefix with one derivative-loss
function, independent of the number of correction stages.
-/

noncomputable section

namespace NavierStokes.MixedFiniteBackground

open Set Filter DiagonalResidual ProblemStatement
open scoped ContDiff Topology BigOperators

section General

variable {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem raw_jetRate {l} {q} {A : ℕ → D → V}
    {g L} {C} {S}
    (hraw : CutStageEstimates.RawStageBounds q A g L C (fun _ _ => 0) S)
    (hS : ∀ᶠ x in l, x ∈ S) (hq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1)
    {j} (hj : 1 ≤ j) m :
    JetRate l q (A j) m (g j - L m) := by
  refine ⟨max (C j m) 0, le_max_right _ _, ?_⟩
  filter_upwards [hS, hq] with x hx hqx
  exact (show ‖iteratedFDeriv ℝ m (A j) x‖ ≤ C j m * q x ^ (g j - L m) by simpa [Real.rpow_zero, mul_one] using hraw j hj m x hx hqx.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg hqx.1.le _))

theorem nonemptyPrefix_jetRate {l} {q} {A : ℕ → D → V}
    {U} {m} {r}
    (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (hzero : JetRate l q (A 0) m r)
    (hpos : ∀ j, 1 ≤ j → JetRate l q (A j) m r) J :
    JetRate l q (DiagonalJetBounds.uncutPrefix A (J + 1)) m r := by
  induction J with
  | zero =>
    rw [(show DiagonalJetBounds.uncutPrefix A (0 + 1) = A 0 by
        funext x
        simp [DiagonalJetBounds.uncutPrefix])]
    exact hzero
  | succ J ih =>
    rw [show J.succ + 1 = (J + 1) + 1 from rfl, (fun A N ↦ show DiagonalJetBounds.uncutPrefix A (N + 1) =
          fun x => DiagonalJetBounds.uncutPrefix A N x + A N x by
        funext x
        exact Finset.sum_range_succ (A · x) N)]
    exact ih.add (hpos (J + 1) (by omega)) hU hlU
      (ContDiffOn.sum (fun j _ => hA j)) (hA (J + 1))

end General

noncomputable def stageVelocity (A B : ℕ → VelocityField) (j : ℕ) : VelocityField :=
  fun x => SpatialCurl.spatialCurl (A j) x + B j x

section

attribute [local simp] DiagonalJetBounds.uncutPrefix

theorem uncutVelocity_zero A B :
    MixedDiagonalResidual.uncutVelocity A B 0 = stageVelocity A B 0 := by
  funext x
  change SpatialCurl.spatialCurl (DiagonalJetBounds.uncutPrefix A (0 + 1)) x +
    DiagonalJetBounds.uncutPrefix B (0 + 1) x =
    SpatialCurl.spatialCurl (A 0) x + B 0 x
  rw [(show DiagonalJetBounds.uncutPrefix A (0 + 1) = A 0 by
      funext x
      simp), (show DiagonalJetBounds.uncutPrefix B (0 + 1) = B 0 by
      funext x
      simp)]

end

theorem uncutVelocity_eq_stagePrefix {U} (hU : IsOpen U)
    A B (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) J :
    EqOn (MixedDiagonalResidual.uncutVelocity A B J)
      (DiagonalJetBounds.uncutPrefix (stageVelocity A B) (J + 1)) U := by
  intro x hx
  change SpatialCurl.spatialCurl (∑ i ∈ Finset.range (J + 1), A i ·) x +
    (∑ i ∈ Finset.range (J + 1), B i x) =
    ∑ i ∈ Finset.range (J + 1), (SpatialCurl.spatialCurl (A i) x + B i x)
  rw [(PhysicalParticularWave.spatialCurl_finset_sum (Finset.range (J + 1)) A
      (fun j _ => (hA j).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp)))]
  rw [Finset.sum_add_distrib]

/-- This version only needs a bound for the initialized physical velocity.
It imposes no growth assumption on the gauge of the initial potential. -/
noncomputable def initialBackgroundLoss (Lzero LA LB : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (Lzero m) (max (LA (m + 1)) (LB m))

theorem mixed_background_from_initial {l} {q}
    {A B : ℕ → VelocityField} {g LA LB Lzero}
    {CA CB} {U S}
    (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U)
    (hS : ∀ᶠ x in l, x ∈ S) (hq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (hB : ∀ j, ContDiffOn ℝ ∞ (B j) U)
    (hrawA : CutStageEstimates.RawStageBounds q A g LA CA (fun _ _ => 0) S)
    (hrawB : CutStageEstimates.RawStageBounds q B g LB CB (fun _ _ => 0) S)
    (hg : ∀ j, 1 ≤ j → 0 ≤ g j)
    (hzero : ∀ m, JetRate l q (MixedDiagonalResidual.uncutVelocity A B 0) m (-Lzero m))
    J m :
    JetRate l q (MixedDiagonalResidual.uncutVelocity A B J) m
      (-initialBackgroundLoss Lzero LA LB m) := by
  have hLA : LA (m + 1) ≤ initialBackgroundLoss Lzero LA LB m :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hLB : LB m ≤ initialBackgroundLoss Lzero LA LB m :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hC (j : ℕ) : ContDiffOn ℝ ∞ (SpatialCurl.spatialCurl (A j)) U := by
    intro x hx
    exact (SpatialCurl.contDiffAt_spatialCurl ((hA j).contDiffAt (hU.mem_nhds hx))
      (by simp)).contDiffWithinAt
  exact (nonemptyPrefix_jetRate hU hlU (fun j ↦ ((hC j).add (hB j) : ContDiffOn ℝ ∞ (stageVelocity A B j) U)) (show JetRate l q (stageVelocity A B 0) m
      (-initialBackgroundLoss Lzero LA LB m) by
      have hz := (hzero m).weaken hq (neg_le_neg (le_max_left _ _ : Lzero m ≤ initialBackgroundLoss Lzero LA LB m))
      rwa [uncutVelocity_zero] at hz) (fun j hj ↦ show JetRate l q (stageVelocity A B j) m
      (-initialBackgroundLoss Lzero LA LB m) by
      have hD := hg j hj
      exact (((raw_jetRate hrawA hS hq hj (m + 1)).spatialCurl hU hlU (hA j)).weaken hq
          (show -initialBackgroundLoss Lzero LA LB m ≤ g j - LA (m + 1) by linarith)).add ((raw_jetRate hrawB hS hq hj m).weaken hq
          (show -initialBackgroundLoss Lzero LA LB m ≤ g j - LB m by linarith)) hU hlU (hC j) (hB j)) J).congr_on hU hlU
    (uncutVelocity_eq_stagePrefix hU A B hA J).symm

end NavierStokes.MixedFiniteBackground
