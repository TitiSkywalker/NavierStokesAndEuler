module

public import NavierStokes.HolomorphicFamily
public import NavierStokes.AxisHolomorphic
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Joint smoothness of the actual holomorphic axis profile

The uniform bounds for the next radial derivative imply continuity in the
supremum norm on every closed parameter disk. A uniform mean-value remainder
then identifies the actual derivative of the disk-valued curve. Iterating this
argument and using the fixed-contour holomorphic-family theorem proves joint
real smoothness of the constructed extension.
-/

noncomputable section

open Set Metric Filter Asymptotics
open scoped Topology ContDiff
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisEvaluation
open NavierStokes.AxisHolomorphic NavierStokes.CauchyRestriction

namespace NavierStokes.AxisHolomorphicJoint
open scoped Topology ContDiff

/-- The actual holomorphic profile restricted to a closed parameter disk.
The zero fallback in `family` is used only outside the proved radial domain. -/
noncomputable def diskProfile (I : Window) (ε : ℝ) (A : AxisSpace I ε)
    (c : ℂ) (σ : ℝ) (k : ℕ) : ℝ → C(Disk c σ, ℂ) :=
  CompactSmoothFamily.family (closedBall c σ)
    (fun p => complexProfile I ε A k p.1 p.2)

theorem diskProfile_apply I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
    c σ (hK : closedBall c σ ⊆ parameterStrip I (ε * (1 - s)))
    k {Y} (hY : |Y| ≤ R) z :
    diskProfile I ε A c σ k Y z = complexProfile I ε A k Y z := by
  apply CompactSmoothFamily.family_apply
  exact (complexProfile_analytic I hε hR hs hs1 A k hY).continuousOn.comp_continuous
    continuous_subtype_val (hK ·.2)

theorem diskProfile_continuousOn I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
    c σ (hK : closedBall c σ ⊆ parameterStrip I (ε * (1 - s)))
    k : ContinuousOn (diskProfile I ε A c σ k) (Ioo (-R) R) := by
  let B : NNReal := ⟨(2 * jetConstant R s (k + 1)) * ‖A‖,
    mul_nonneg (mul_nonneg (by norm_num) (jetConstant_nonneg hR hs hs1 _)) (norm_nonneg A)⟩
  exact (show LipschitzOnWith B (diskProfile I ε A c σ k) (Ioo (-R) R) by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro Y hY Y' hY'
      exact (fun I {ε R s : ℝ} (hε : 0 < ε)
        (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
        c σ (hK : closedBall c σ ⊆ parameterStrip I (ε * (1 - s)))
        k {Y Y' : ℝ} (hY : |Y| < R) (hY' : |Y'| < R) ↦ show ‖diskProfile I ε A c σ k Y' - diskProfile I ε A c σ k Y‖ ≤
          ((2 * jetConstant R s (k + 1)) * ‖A‖) * ‖Y' - Y‖ by
          apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (jetConstant_nonneg hR hs hs1 _)) (norm_nonneg A) : 0 ≤ (2 * jetConstant R s (k + 1)) * ‖A‖) (norm_nonneg (Y' - Y)))).2
          intro z
          simp only [ContinuousMap.sub_apply,
            diskProfile_apply I hε hR hs hs1 A c σ hK k hY.le z,
            diskProfile_apply I hε hR hs hs1 A c σ hK k hY'.le z]
          apply (convex_Ioo (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f' := fun y => complexProfile I ε A (k + 1) y z)
            (fun y hy => (complexProfile_hasDerivAt_Y I hε hR hs hs1 A k
              (abs_lt.2 hy) (hK z.2)).hasDerivWithinAt)
            (fun y hy => complexProfile_bound I hε hR hs hs1 A (k + 1)
              (abs_lt.2 hy).le (hK z.2).2.le)
            (abs_lt.1 hY) (abs_lt.1 hY')) I hε hR hs hs1 A c σ hK k
        (abs_lt.2 hY') (abs_lt.2 hY)).continuousOn

/-- Genuine joint real smoothness of every radial jet of the holomorphic axis
profile on the same radial interval and the same parameter strip. -/
theorem complexProfile_joint_smooth I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A k :
    ContDiffOn ℝ ∞ (fun p => complexProfile I ε A k p.1 p.2)
      (Ioo (-R) R ×ˢ parameterStrip I (ε * (1 - s))) := by
  intro p hp
  obtain ⟨σ, hσ, hK⟩ := nhds_basis_closedBall.mem_iff.1
    ((parameterStrip_isOpen I (ε * (1 - s))).mem_nhds hp.2)
  exact ((HolomorphicFamily.contDiffOn_of_disk_family p.2 hσ
      (diskProfile I ε A p.2 σ k) (complexProfile I ε A k)
      ((fun I {ε R s : ℝ} (hε : 0 < ε)
        (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
        c σ (hK : closedBall c σ ⊆ parameterStrip I (ε * (1 - s)))
        k ↦ show ContDiffOn ℝ ∞ (diskProfile I ε A c σ k) (Ioo (-R) R) by
          apply contDiffOn_infty.2
          intro n
          exact (fun I {ε R s : ℝ} (hε : 0 < ε)
              (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
              c σ (hK : closedBall c σ ⊆ parameterStrip I (ε * (1 - s)))
              (n : ℕ) ↦ show ∀ k, ContDiffOn ℝ n (diskProfile I ε A c σ k) (Ioo (-R) R) by
              induction n with
              | zero =>
                intro k
                exact contDiffOn_zero.2 (diskProfile_continuousOn I hε hR hs hs1 A c σ hK k)
              | succ n ih =>
                intro k
                have hd (y : ℝ) (hy : y ∈ Ioo (-R) R) :=
                  (fun I {ε R s : ℝ} (hε : 0 < ε)
                    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
                    c σ (hK : closedBall c σ ⊆ parameterStrip I (ε * (1 - s)))
                    k {Y : ℝ} (hY : |Y| < R) ↦ show HasDerivAt (diskProfile I ε A c σ k) (diskProfile I ε A c σ (k + 1) Y) Y by
                      apply (fun {K : Type} [TopologicalSpace K] [CompactSpace K]
                          {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
                          {S : Set ℝ} (hS : IsOpen S) (V V' : ℝ → C(K, E))
                          (hc : ContinuousOn V' S)
                          (hd : ∀ y ∈ S, ∀ z : K, HasDerivAt (V · z) (V' y z) y)
                          {y : ℝ} (hy : y ∈ S) ↦ show HasDerivAt V (V' y) y by
                          rw [hasDerivAt_iff_isLittleO_nhds_zero]
                          apply isLittleO_iff.2
                          intro ε hε
                          have hin : ∀ᶠ q in 𝓝 y, q ∈ S := hS.mem_nhds hy
                          obtain ⟨δ, hδ, hA⟩ := Metric.eventually_nhds_iff.1 (hin.and (show ∀ᶠ q in 𝓝 y, ‖V' q - V' y‖ < ε by
                              simpa only [dist_eq_norm] using
                                (Metric.tendsto_nhds.1 (hc.continuousAt (hS.mem_nhds hy)) ε hε)))
                          filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with v hv
                          have hyv : y + v ∈ ball y δ := by aesop
                          apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg v))).2
                          intro z
                          simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply]
                          have hB : ∀ q ∈ ball y δ, ‖V' q z - V' y z‖ ≤ ε := by
                            intro q hq
                            exact ((V' q - V' y).norm_coe_le_norm z).trans (hA hq).2.le
                          have hC := (convex_ball y δ).norm_image_sub_le_of_norm_hasDerivWithin_le
                            (show ∀ q ∈ ball y δ,
                              HasDerivWithinAt (fun q => V q z - q • V' y z)
                                (V' q z - V' y z) (ball y δ) q by
                                intro q hq
                                simpa only [one_smul, id_eq] using
                                  ((hd q (hA hq).1 z).fun_sub ((hasDerivAt_id q).smul_const (V' y z))).hasDerivWithinAt) hB (mem_ball_self hδ) hyv
                          rw [(show V (y + v) z - V y z - v • V' y z =
                              (V (y + v) z - (y + v) • V' y z) - (V y z - y • V' y z) by
                              rw [add_smul]
                              abel)]
                          simpa only [add_sub_cancel_left] using hC) isOpen_Ioo _ _
                        (diskProfile_continuousOn I hε hR hs hs1 A c σ hK (k + 1)) _ (abs_lt.1 hY)
                      intro y hy z
                      have hy' : |y| < R := abs_lt.2 hy
                      rw [diskProfile_apply I hε hR hs hs1 A c σ hK (k + 1) hy'.le z]
                      apply (complexProfile_hasDerivAt_Y I hε hR hs hs1 A k hy' (hK z.2)).congr_of_eventuallyEq
                      filter_upwards [isOpen_Ioo.mem_nhds hy] with q hq
                      exact diskProfile_apply I hε hR hs hs1 A c σ hK k (abs_lt.2 hq).le z) I hε hR hs hs1 A c σ hK k (abs_lt.2 hy)
                simpa only [Nat.cast_add, Nat.cast_one] using (show ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
                    (diskProfile I ε A c σ k) (Ioo (-R) R) by
                    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
                    refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, ?_, ?_⟩
                    · simp
                    · exact (ih (k + 1)).congr (fun y hy => (hd y hy).deriv))) I hε hR hs hs1 A c σ hK n k) I hε hR hs hs1 A p.2 σ hK k)
      (fun y hy => (complexProfile_analytic I hε hR hs hs1 A k (abs_lt.2 hy).le).differentiableOn.mono
        (ball_subset_closedBall.trans hK))
      (fun y hy z => diskProfile_apply I hε hR hs hs1 A p.2 σ hK k (abs_lt.2 hy).le z)).contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
    ⟨hp.1, mem_ball_self hσ⟩)).contDiffWithinAt

end NavierStokes.AxisHolomorphicJoint
