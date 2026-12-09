module

public import NavierStokes.SolenoidalDiagonal
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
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
public import Init.Tactics
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-!
# Quantitative jets of the actual diagonal sum

Local finiteness identifies derivatives of the actual `tsum` with finite sums
of actual `iteratedFDeriv`s. Pointwise stage estimates then give quantitative
tail estimates. The stage estimates themselves are explicit hypotheses, not
conclusions of the numerical cutoff selection. The prefix must depend on the
requested derivative order and decay power; no fixed tail is declared flat.
-/

noncomputable section

namespace NavierStokes.DiagonalJetBounds

open Set Filter Function
open scoped Topology BigOperators ContDiff

section LocalSums

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem finite_sum_jet {F : ℕ → E → V} {x}
    (hF : ∀ j, ContDiffAt ℝ ∞ (F j) x) K m :
    iteratedFDeriv ℝ m (∑ j ∈ Finset.range K, F j ·) x =
      ∑ j ∈ Finset.range K, iteratedFDeriv ℝ m (F j) x := by
  simpa [iteratedFDerivWithin_univ] using
    iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ x) (show ∀ j ∈ Finset.range K, ContDiffWithinAt ℝ m (F j) univ x by
        intro j _
        exact ((hF j).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffWithinAt)

/-- A common zero tail gives smoothness of the actual sum and termwise
derivative identities. Summability here is proved by finite support. -/
theorem tsum_jet_identity {F : ℕ → E → V} {x}
    (hloc : ∃ K, ∀ᶠ y in 𝓝 x, ∀ j, K ≤ j → F j y = 0)
    (hF : ∀ j, ContDiffAt ℝ ∞ (F j) x) :
    ContDiffAt ℝ ∞ (∑' j : ℕ, F j ·) x ∧
      ∀ m, Summable (fun j => iteratedFDeriv ℝ m (F j) x) ∧
        iteratedFDeriv ℝ m (∑' j : ℕ, F j ·) x =
          ∑' j, iteratedFDeriv ℝ m (F j) x := by
  obtain ⟨K, hK⟩ := hloc
  have heq : (∑' j : ℕ, F j ·) =ᶠ[𝓝 x]
      (∑ j ∈ Finset.range K, F j ·) := by
    filter_upwards [hK] with y hy
    apply tsum_eq_sum
    intro j hj
    exact hy j (Nat.le_of_not_gt (by simpa [Finset.mem_range] using hj))
  refine ⟨(ContDiffAt.sum (fun j _ => hF j) : ContDiffAt ℝ ∞ (∑ j ∈ Finset.range K, F j ·) x).congr_of_eventuallyEq heq, fun m => ?_⟩
  have hA : ∀ j, K ≤ j → iteratedFDeriv ℝ m (F j) x = 0 := by
    intro j hj
    simpa [iteratedFDeriv_fun_zero, Pi.zero_apply] using ((SolenoidalDiagonal.iteratedFDeriv_eventuallyEq (hK.mono (fun _ hy => hy j hj) : F j =ᶠ[𝓝 x] (fun _ => 0)) m).self_of_nhds)
  refine ⟨(show Summable (fun j => iteratedFDeriv ℝ m (F j) x) by
      apply summable_of_ne_finset_zero (s := Finset.range K)
      intro j hj
      exact hA j (Nat.le_of_not_gt (by simpa [Finset.mem_range] using hj))), ?_⟩
  calc
    _ = iteratedFDeriv ℝ m (∑ j ∈ Finset.range K, F j ·) x :=
      (SolenoidalDiagonal.iteratedFDeriv_eventuallyEq heq m).self_of_nhds
    _ = ∑ j ∈ Finset.range K, iteratedFDeriv ℝ m (F j) x := finite_sum_jet hF K m
    _ = ∑' j, iteratedFDeriv ℝ m (F j) x := by
      symm
      apply tsum_eq_sum
      intro j hj
      exact hA j (Nat.le_of_not_gt (by simpa [Finset.mem_range] using hj))

end LocalSums

section Scalar

end Scalar

section Quantitative

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bound for actual stage derivatives transfers to the actual remainder.
The conclusion includes the exact geometric tail coefficient. -/
theorem norm_tsum_sub_prefix_jet_le {F : ℕ → E → V} {x}
    (hloc : ∃ K, ∀ᶠ y in 𝓝 x, ∀ j, K ≤ j → F j y = 0)
    (hF : ∀ j, ContDiffAt ℝ ∞ (F j) x)
    g (hg : Monotone g) (L q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    J m
    (hbound : ∀ j, J < j →
      ‖iteratedFDeriv ℝ m (F j) x‖ ≤ (1 / 2 : ℝ) ^ j * q ^ (g j - L)) :
    ‖iteratedFDeriv ℝ m
      (fun y => (∑' j, F j y) - ∑ j ∈ Finset.range (J + 1), F j y) x‖ ≤
        (1 / 2 : ℝ) ^ J * q ^ (g (J + 1) - L) := by
  obtain ⟨hA, hid⟩ : Summable (fun n => iteratedFDeriv ℝ m (F (J + 1 + n)) x) ∧
      iteratedFDeriv ℝ m
        (fun y => (∑' j, F j y) - ∑ j ∈ Finset.range (J + 1), F j y) x =
          ∑' n, iteratedFDeriv ℝ m (F (J + 1 + n)) x := by
    obtain ⟨hB, hE⟩ := tsum_jet_identity hloc hF
    obtain ⟨hA, hid⟩ := hE m
    refine ⟨by simpa [Nat.add_comm] using ((summable_nat_add_iff (f := fun j => iteratedFDeriv ℝ m (F j) x) (J + 1)).2 hA : Summable (fun n => iteratedFDeriv ℝ m (F (n + (J + 1))) x)), ?_⟩
    have hm : (m : WithTop ℕ∞) ≤ ∞ :=
      ENat.natCast_le_of_coe_top_le_withTop le_rfl m
    rw [fun_iteratedFDeriv_sub_apply (hB.of_le hm) ((ContDiffAt.sum (fun j _ => hF j) : ContDiffAt ℝ ∞
        (∑ j ∈ Finset.range (J + 1), F j ·) x).of_le hm),
      hid, finite_sum_jet hF (J + 1) m]
    calc
      _ = ∑' n, iteratedFDeriv ℝ m (F (n + (J + 1))) x := by
        apply sub_eq_iff_eq_add.2
        exact (hA.sum_add_tsum_nat_add (J + 1)).symm.trans (add_comm _ _)
      _ = _ := tsum_congr (fun n => congrArg
        (fun j => iteratedFDeriv ℝ m (F j) x) (Nat.add_comm n (J + 1)))
  obtain ⟨hC, hD⟩ := (show Summable (fun n =>
   (1 / 2 : ℝ) ^ (J + 1 + n) * q ^ (g (J + 1 + n) - L)) ∧
   (∑' n, (1 / 2 : ℝ) ^ (J + 1 + n) * q ^ (g (J + 1 + n) - L)) ≤
   (1 / 2 : ℝ) ^ J * q ^ (g (J + 1) - L) by
      simpa [(fun _ => by ring : ∀ j, 2 * g j / 2 = g j)] using
        DiagonalScale.weighted_tail_bound (2 * g ·) (fun i j hij =>
            mul_le_mul_of_nonneg_left (hg hij) (by norm_num) : Monotone (2 * g ·)) L q hq hq1 J)
  rw [hid]
  exact (hA.hasSum.norm_le_of_bounded hC.hasSum
    (fun n => hbound (J + 1 + n) (by omega))).trans hD

/-- The stage estimates needed by the diagonal argument, stated on actual
cut potentials and their actual derivatives. Stage zero is exempt; stage `j`
controls the finite list of derivatives through `j+2`. -/
def CutStageBounds (a : ℕ → ℝ) (q : E → ℝ) (A : ℕ → E → V)
    (g L : ℕ → ℝ) (U : Set E) : Prop :=
  ∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ x ∈ U,
    ‖iteratedFDeriv ℝ m (SolenoidalDiagonal.cutStage a q A j) x‖ ≤
      (1 / 2 : ℝ) ^ j * (q x) ^ (g j - L m)

/-- The quantitative bound for the concrete cutoff-potential `tsum` already
constructed in `SolenoidalDiagonal`. -/
theorem potential_tail_jet_bound {a} (ha : Tendsto a atTop atTop)
    {q} {A : ℕ → E → V} {g L} {U}
    (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hg : Monotone g)
    (hb : CutStageBounds a q A g L U) {x} (hx : x ∈ U)
    (hqx : 0 < q x) (hqx1 : q x ≤ 1) J m (hm : m ≤ J + 3) :
    ‖iteratedFDeriv ℝ m
      (fun y => SolenoidalDiagonal.potentialSum a q A y -
        SolenoidalDiagonal.partialPotential a q A (J + 1) y) x‖ ≤
      (1 / 2 : ℝ) ^ J * (q x) ^ (g (J + 1) - L m) := by
  have hB := hq.contDiffAt (hU.mem_nhds hx)
  exact norm_tsum_sub_prefix_jet_le
    (SolenoidalDiagonal.eventually_zero_tail ha hB.continuousAt hqx A)
    (SolenoidalDiagonal.cutStage_contDiffAt hB (fun j => (hA j).contDiffAt (hU.mem_nhds hx) : ∀ j, ContDiffAt ℝ ∞ (A j) x)) g hg (L m) (q x) hqx hqx1
    J m (fun j hj => hb j (by omega) m (by omega) x hx)

end Quantitative

section UncutPrefix

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The original finite stage, before multiplying its potentials by cutoffs. -/
def uncutPrefix (A : ℕ → E → V) (N : ℕ) (x : E) : V :=
  ∑ j ∈ Finset.range N, A j x

omit [NormedSpace ℝ E] in
/-- A single small-scale neighborhood makes the whole finite prefix equal
to the original prefix locally in the spatial variables. Consequently every
derivative order, not just the values at the point, agrees. -/
theorem partialPotential_eventuallyEq_uncut a q
    (A : ℕ → E → V) N :
    ∃ δ, 0 < δ ∧ ∀ x, ContinuousAt q x → |q x| < δ →
      SolenoidalDiagonal.partialPotential a q A N =ᶠ[𝓝 x] uncutPrefix A N := by
  obtain ⟨δ, hδ, hA⟩ := Metric.mem_nhds_iff.1
    (SmoothCutoffs.finite_scaledCutoffs_eventually_one (Finset.range N) a)
  refine ⟨δ, hδ, fun x hq hx => ?_⟩
  filter_upwards [hq (Metric.isOpen_ball.mem_nhds (show q x ∈ Metric.ball (0 : ℝ) δ by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx))] with y hy
  apply Finset.sum_congr rfl
  intro j hj
  change SmoothCutoffs.scaledCutoff (a j) (q y) • A j y = A j y
  rw [hA hy j hj, one_smul]

end UncutPrefix

end NavierStokes.DiagonalJetBounds
