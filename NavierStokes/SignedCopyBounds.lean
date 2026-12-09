module

public import NavierStokes.PeriodizedWaveBounds
public import NavierStokes.UniformPrimaryWeights
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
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
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.SignedWaveUpdate
open Real

@[expose] public section

/-!
# Uniform native-cell bounds for actual signed coefficients

The constants in every `LocalJets` conclusion precede both band and copy.
The input functions need smoothness and jets only on their own native cells.
The matrix inverse, signed square-root quotient and projected pressure are
computed from the primitive input functions.
-/

noncomputable section

namespace NavierStokes.SignedCopyBounds

open Set Function Filter WeightedClasses PeriodizedWaveBounds
open scoped ContDiff Topology BigOperators

variable {D E F G I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-- The quantitative chain rule needs only the actual finite jet at the
point. No common smooth extension of the native copies is required. -/
theorem comp_jet_bound_at {f} {g : ℝ → ℝ} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    n {C B}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hB : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * B ^ n := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (nat_le_infty n) (by simp)
  obtain ⟨V, hV, hgV⟩ := hg.contDiffOn (nat_le_infty n) (by simp)
  obtain ⟨T, hTV, hT, hE⟩ := mem_nhds_iff.1 hV
  obtain ⟨O, hA, hO, hxO⟩ := mem_nhds_iff.1
    (inter_mem hU (hf.continuousAt.eventually (hT.mem_nhds hE)))
  have hD : MapsTo f O T := fun y hy => (hA hy).2
  simpa [iteratedFDerivWithin_of_isOpen n hO hxO] using (norm_iteratedFDerivWithin_comp_le (hgV.mono hTV)
      (hfU.mono (fun y hy => (hA hy).1)) (le_refl (n : WithTop ℕ∞))
      hT.uniqueDiffOn hO.uniqueDiffOn hD hxO
      (by intro i hi; rw [iteratedFDerivWithin_of_isOpen i hT (hD hxO)]; exact hC i hi)
      (by intro i hi hin; rw [iteratedFDerivWithin_of_isOpen i hO hxO]; exact hB i hi hin))

section LocalOperations

variable {s : StripData D} {K : ℕ → I → Set D} {w v : ℕ → D → ℝ} {α β : ℝ}

theorem local_congr {f g : ℕ → I → D → E} (hf : LocalJets s w α K f)
    (he : ∀ n i x, x ∈ s.domain → x ∈ K n i → f n i =ᶠ[𝓝 x] g n i) :
    LocalJets s w α K g := by
  refine ⟨fun n i x hx hi => (hf.smooth n i x hx hi).congr_of_eventuallyEq
    (he n i x hx hi).symm, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n i x hx hi j hj
  rw [← jets_eq_of_germ (he n i x hx hi) j]
  exact hb n i x hx hi j hj

theorem local_of_eq {f g : ℕ → I → D → E} (hf : LocalJets s w α K f)
    (he : ∀ n i x, f n i x = g n i x) : LocalJets s w α K g :=
  local_congr hf (fun n i _ _ _ => Eventually.of_forall (he n i))

theorem local_sub {f g : ℕ → I → D → E} (hf : LocalJets s w α K f)
    (hg : LocalJets s w α K g) (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w α K (fun n i x => f n i x - g n i x) := by
  simpa [sub_eq_add_neg] using hf.add ((fun {f : ℕ → I → D → E} hf ↦ show LocalJets s w α K (fun n i x => -f n i x) by
      simpa [_root_.neg_apply, ContinuousLinearMap.id_apply] using
        hf.map (-(ContinuousLinearMap.id ℝ E))) hg) hw

theorem local_mul {f g : ℕ → I → D → ℝ}
    (hf : LocalJets s w α K f) (hg : LocalJets s v β K g)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hv : ∀ n x, x ∈ s.domain → 0 ≤ v n x) :
    LocalJets s (fun n x => w n x * v n x) (α + β) K (fun n i x => f n i x * g n i x) := by
  simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ) hw hv

theorem local_coeff_mul {f g : ℕ → I → D → ℝ}
    (hf : LocalJets s (fun _ _ => 1) 0 K f) (hg : LocalJets s w α K g)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w α K (fun n i x => f n i x * g n i x) := by
  simpa [one_mul, zero_add] using local_mul hf hg (fun _ _ _ => zero_le_one) hw

theorem local_band_smul {r} {f : ℕ → I → D → E}
    (hf : LocalJets s w α K f) (hr : BandBound s β r)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w (α + β) K (fun n i x => r n • f n i x) := by
  have hh := (show LocalJets s (fun _ _ => 1) β K (fun n _ (_ : D) => r n) by
      apply LocalJets.of_memClass
      simpa using (unweighted_const s (1 : ℝ)).band_smul hr).bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ _ => zero_le_one) hw
  simp [one_mul, add_comm] at hh
  exact hh

/-- A band coefficient may itself depend on the copy. Its bound is still
chosen before that index, so this also permits a joint label/copy index. -/
theorem local_indexed_band_smul {r} {f : ℕ → I → D → E}
    (hf : LocalJets s w α K f) (hr : UniformPrimaryWeights.UniformBandBound s β r)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w (α + β) K (fun n i x => r i n • f n i x) := by
  obtain ⟨C, hC, p, hb⟩ := hr
  have hh := (show LocalJets s (fun _ _ => 1) β K (fun n i (_ : D) => r i n) by
      refine ⟨fun _ _ _ _ _ => contDiffAt_const, fun _ => ⟨C, hC, p, ?_⟩⟩
      intro n i x hx hi j hj
      by_cases hj0 : j = 0
      · subst j
        rw [norm_iteratedFDeriv_zero]
        simp [majorant, mul_one]
        exact (hb i n).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) p)
          (mul_nonneg hC (rpow_pos_of_pos (s.epsilon_pos n) β).le))
      · rw [iteratedFDeriv_const_of_ne hj0]
        simpa [Pi.zero_apply, norm_zero] using majorant_nonneg s (fun _ _ => 1) β hC p n x zero_le_one).bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ _ => zero_le_one) hw
  simp [one_mul, add_comm] at hh
  exact hh

theorem local_inv {f}
    (hf : LocalJets s (fun _ _ => 1) 0 K f) {b M : ℝ} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ |f n i x|)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → |f n i x| ≤ M) :
    LocalJets s (fun _ _ => 1) 0 K (fun n i x => (f n i x)⁻¹) := by
  let C : Set ℝ := Metric.closedBall 0 M ∩ {x | b ≤ |x|}
  apply (fun {f : ℕ → I → D → ℝ}
      hf
      {g : ℝ → ℝ} {U C : Set ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
      (hC : IsCompact C) (hCU : C ⊆ U)
      (hD : ∀ n i x, x ∈ s.domain → x ∈ K n i → f n i x ∈ C) ↦ show LocalJets s (fun _ _ => 1) 0 K (fun n i x => g (f n i x)) by
      refine ⟨fun n i x hx hi => (hg.contDiffAt (hU.mem_nhds (hCU (hD n i x hx hi)))).comp x
        (hf.smooth n i x hx hi), ?_⟩
      intro m
      obtain ⟨A, hA, p, ha⟩ := hf.bounds m
      obtain ⟨B, hB, hb⟩ := PhaseJetBounds.compact_jet_bound hU hg hC hCU m
      refine ⟨m.factorial * B * (A + 1) ^ m, by positivity, p * m, ?_⟩
      intro n i x hx hi j hj
      have hJ : 1 ≤ (A + 1) * s.growth n x ^ p :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (s.one_le_growth n x))
      calc
        _ ≤ j.factorial * B * ((A + 1) * s.growth n x ^ p) ^ j := (comp_jet_bound_at (hf.smooth n i x hx hi)
            (hg.contDiffAt (hU.mem_nhds (hCU (hD n i x hx hi)))) j
            (fun k hk => hb k (hk.trans hj) (f n i x) (hD n i x hx hi))
            (fun k hk hkj => ((fun k (hk : k ≤ m) ↦ show ‖iteratedFDeriv ℝ k (f n i) x‖ ≤ (A + 1) * s.growth n x ^ p by
                have h := ha n i x hx hi k hk
                simp [majorant, rpow_zero, mul_one] at h
                exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (s.growth_nonneg n x) p))) k (hkj.trans hj)).trans
              (by simpa [pow_one] using pow_le_pow_right₀ hJ hk)))
        _ ≤ m.factorial * B * ((A + 1) * s.growth n x ^ p) ^ m := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) (zero_le_one.trans hB)
          · exact pow_le_pow_right₀ hJ hj
          · positivity
          · positivity
        _ = _ := by simp [majorant, rpow_zero, mul_one, mul_pow]; ring) hf isClosed_singleton.isOpen_compl
    (contDiffOn_id.inv (fun _ h => h))
    ((isCompact_closedBall 0 M).inter_right (isClosed_le continuous_const continuous_abs))
    (C := C)
  · intro x hx he
    have hh : b ≤ |x| := hx.2
    rw [mem_singleton_iff.1 he, abs_zero] at hh
    linarith
  · aesop

end LocalOperations

/-! ## The actual square-root quotient at a native point -/

section QuotientAt

open WeightedQuotients

theorem normalized_jet_at {f} {x : D} (hf : ContDiffAt ℝ ∞ f x)
    {w B} (hw : 0 < w) j
    (hjet : ‖iteratedFDeriv ℝ j f x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ j (normalizeAt w f) x‖ ≤ B := by
  change ‖iteratedFDeriv ℝ j (w⁻¹ * f ·) x‖ ≤ B
  rw [norm_jet_const_mul hf, abs_of_pos (inv_pos.2 hw)]
  simpa [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using (mul_le_mul_of_nonneg_left hjet (inv_pos.2 hw).le)

theorem signed_jet_at {g r} {x : D}
    (hg : ContDiffAt ℝ ∞ g x) (hr : ContDiffAt ℝ ∞ r x) (hpos : 0 < g x)
    {w B} (hw : 0 < w) (hB : 1 ≤ B) m
    (hlo : w / B ≤ g x)
    (hgj : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ w * B)
    (hrj : ∀ i ≤ m, ‖iteratedFDeriv ℝ i r x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ m (fun y => r y / (2 * sqrt (g y))) x‖ ≤
      sqrt w * SignedCovariance.signedJetCost m * B ^ (2 * m + 2) := by
  obtain ⟨_, hi⟩ := normalized_bounds hw hB (show ∀ y ∈ ({x} : Set D), 0 < g y by
      intro y hy
      simpa [mem_singleton_iff.1 hy] using hpos) (mem_singleton x) hlo (show g x ≤ w * B by simpa [norm_iteratedFDeriv_zero, norm_eq_abs, abs_of_pos hpos] using hgj 0 (Nat.zero_le m))
  have hG : ContDiffAt ℝ ∞ (normalizeAt w g) x := contDiffAt_const.mul hg
  have hR : ContDiffAt ℝ ∞ (normalizeAt w r) x := contDiffAt_const.mul hr
  have hGp : 0 < normalizeAt w g x := mul_pos (inv_pos.2 hw) hpos
  have hP : ContDiffAt ℝ ∞ (normalizeAt w g · ^ (-(1/2 : ℝ))) x :=
    hG.rpow_const_of_ne hGp.ne'
  obtain ⟨O, hD, hO, hxO⟩ := mem_nhds_iff.1 (hg.continuousAt.eventually (Ioi_mem_nhds hpos))
  rw [jet_congr (signed_rescale_eventually hO (fun y hy => hD hy) hxO hw (r := r)) m, norm_jet_const_mul (hR.mul hP),
    abs_of_pos (div_pos (sqrt_pos.2 hw) (by norm_num))]
  apply (mul_le_mul_of_nonneg_left ((fun {f g : D → ℝ} {x : D}
        (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
        n {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
        (hfj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
        (hgj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B) ↦ show ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ chooseSum n * A * B by
        obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (nat_le_infty n) (by simp)
        obtain ⟨V, hV, hgV⟩ := hg.contDiffOn (nat_le_infty n) (by simp)
        obtain ⟨O, hC, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem hU hV)
        have hh := norm_iteratedFDerivWithin_mul_le (hfU.mono (hC.trans inter_subset_left))
          (hgV.mono (hC.trans inter_subset_right)) hO.uniqueDiffOn hxO (le_refl (n : WithTop ℕ∞))
        simp [iteratedFDerivWithin_of_isOpen _ hO hxO] at hh
        apply hh.trans
        calc
          _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A * B := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hfj k (Nat.le_of_lt_succ (Finset.mem_range.1 hk) : k ≤ n)) (Nat.cast_nonneg _))
              (hgj (n-k) (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)
          _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; rfl) hR hP m (zero_le_one.trans hB)
      (mul_nonneg (orderBound_nonneg _ _) (pow_nonneg (zero_le_one.trans hB) _))
      (fun i hi' => normalized_jet_at hr hw i (hrj i hi')) (fun i hi' =>
          (fun {f : D → ℝ} {x : D} hf
            (hpos : 0 < f x) p m {B : ℝ} (hB : 1 ≤ B)
            (hH : f x ^ p ≤ B) (hE : (f x)⁻¹ ≤ B)
            (hF : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B) {j : ℕ} (hj : j ≤ m) ↦ show ‖iteratedFDeriv ℝ j (f · ^ p) x‖ ≤ orderBound p m * B ^ (2 * m + 1) by
              have hh := comp_jet_bound_at hf (contDiffAt_rpow_const_of_ne hpos.ne') j
                (fun i hi => rpow_jet_bound p hB hpos hH hE hi)
                (fun i hi hij => (hF i (hij.trans hj)).trans
                  (by simpa [pow_one] using pow_le_pow_right₀ hB hi))
              rw [(show (j.factorial : ℝ) * (coeffBound p j * B ^ (j + 1)) * B ^ j =
                  (j.factorial * coeffBound p j) * B ^ (2 * j + 1) by
                  rw [show 2 * j + 1 = (j + 1) + j by omega, pow_add]
                  ring)] at hh
              exact hh.trans (mul_le_mul (orderBound_le p hj) (pow_le_pow_right₀ hB (by omega))
                (pow_nonneg (zero_le_one.trans hB) _) (orderBound_nonneg p m))) hG hGp _ m hB (neg_half_power_bound hB hGp hi) hi
            (fun k hk => normalized_jet_at hg hw k (hgj k hk)) hi' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (normalizeAt w g · ^ (-(1/2 : ℝ))) x‖ ≤
      orderBound (-(1/2 : ℝ)) m * B ^ (2 * m + 1))) (div_pos (sqrt_pos.2 hw) (by norm_num)).le).trans_eq
  unfold SignedCovariance.signedJetCost
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
  ring

end QuotientAt

section LocalQuotient

variable {s : StripData D} {K : ℕ → I → Set D} {w : ℕ → D → ℝ}
  {g r : ℕ → I → D → ℝ}

theorem local_signed_quotient_zero (hw : ∀ n x, x ∈ s.domain → 0 < w n x)
    (hg : LocalJets s w 0 K g) (hr : LocalJets s w 0 K r)
    {c} (hc : 0 < c)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → c * w n x ≤ g n i x) :
    LocalJets s (fun n x => sqrt (w n x)) 0 K
      (fun n i x => r n i x / (2 * sqrt (g n i x))) := by
  have hp n i x hx hi : 0 < g n i x := (mul_pos hc (hw n x hx)).trans_le (hl n i x hx hi)
  refine ⟨?_, ?_⟩
  · intro n i x hx hi
    exact (hr.smooth n i x hx hi).div
      (contDiffAt_const.mul ((hg.smooth n i x hx hi).sqrt (hp n i x hx hi).ne'))
      (mul_ne_zero (by norm_num) (sqrt_pos.2 (hp n i x hx hi)).ne')
  · intro m
    obtain ⟨C, hC, p, hD⟩ : ∃ C, 1 ≤ C ∧ ∃ p, ∀ n i x, x ∈ s.domain → x ∈ K n i →
      1 ≤ C * s.growth n x ^ p ∧ w n x / (C * s.growth n x ^ p) ≤ g n i x ∧
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (g n i) x‖ ≤ w n x * (C * s.growth n x ^ p)) ∧
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (r n i) x‖ ≤ w n x * (C * s.growth n x ^ p)) := by
      obtain ⟨Cg, hCg, pg, hgj⟩ := hg.bounds m
      obtain ⟨Cr, hCr, pr, hrj⟩ := hr.bounds m
      let C := Cg + Cr + c⁻¹ + 1
      let p := pg + pr
      have hC : 1 ≤ C := by dsimp [C]; linarith [(inv_pos.2 hc).le]
      refine ⟨C, hC, p, ?_⟩
      intro n i x hx hi
      have hm (A : ℝ) (hA : 0 ≤ A) (hAC : A ≤ C) (k : ℕ) (hkp : k ≤ p) :
          A * s.growth n x ^ k ≤ C * s.growth n x ^ p :=
        mul_le_mul hAC (pow_le_pow_right₀ (s.one_le_growth n x) hkp)
          (pow_nonneg (s.growth_nonneg n x) k) (zero_le_one.trans hC)
      have hB : 1 ≤ C * s.growth n x ^ p :=
        one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (s.one_le_growth n x))
      have hp : 0 < g n i x := (mul_pos hc (hw n x hx)).trans_le (hl n i x hx hi)
      refine ⟨hB, ?_, ?_, ?_⟩
      · have hwg : w n x ≤ c⁻¹ * g n i x := by
          simpa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using (mul_le_mul_of_nonneg_left (hl n i x hx hi) (inv_pos.2 hc).le)
        apply (div_le_iff₀ (zero_lt_one.trans_le hB)).2
        simpa [mul_comm] using (div_le_iff₀ hp).1 (((div_le_iff₀ hp).2 hwg : w n x / g n i x ≤ c⁻¹).trans
            (by simpa [pow_zero, mul_one] using (hm (c⁻¹) (inv_pos.2 hc).le (show c⁻¹ ≤ C by dsimp [C]; linarith) 0 (Nat.zero_le _))) : w n x / g n i x ≤ C * s.growth n x ^ p)
      · intro j hj
        have hh := hgj n i x hx hi j hj
        simp [majorant, rpow_zero, mul_one] at hh
        exact hh.trans ((mul_le_mul_of_nonneg_right
          (hm Cg hCg (by dsimp [C]; linarith [(inv_pos.2 hc).le]) pg (by dsimp [p]; omega)) (hw n x hx).le).trans_eq (by ring))
      · intro j hj
        have hh := hrj n i x hx hi j hj
        simp [majorant, rpow_zero, mul_one] at hh
        exact hh.trans ((mul_le_mul_of_nonneg_right
          (hm Cr hCr (by dsimp [C]; linarith [(inv_pos.2 hc).le]) pr (by dsimp [p]; omega)) (hw n x hx).le).trans_eq (by ring))
    refine ⟨SignedCovariance.prefixJetCost m * C ^ (2 * m + 2),
      mul_nonneg (SignedCovariance.prefixJetCost_pos m).le (pow_nonneg (zero_le_one.trans hC) _),
      p * (2 * m + 2), ?_⟩
    intro n i x hx hi j hj
    obtain ⟨hB, hlo, hgj, hrj⟩ := hD n i x hx hi
    calc
      _ ≤ sqrt (w n x) * SignedCovariance.signedJetCost j *
          (C * s.growth n x ^ p) ^ (2 * j + 2) := (signed_jet_at (hg.smooth n i x hx hi) (hr.smooth n i x hx hi) (hp n i x hx hi)
              (hw n x hx) hB j hlo (fun k hk => hgj k (hk.trans hj)) (fun k hk => hrj k (hk.trans hj)))
      _ ≤ sqrt (w n x) * SignedCovariance.prefixJetCost m *
          (C * s.growth n x ^ p) ^ (2 * m + 2) := mul_le_mul (mul_le_mul_of_nonneg_left (SignedCovariance.signedJetCost_le hj)
          (sqrt_nonneg _)) (pow_le_pow_right₀ hB (by omega))
          (pow_nonneg (zero_le_one.trans hB) _)
          (mul_nonneg (sqrt_nonneg _) (SignedCovariance.prefixJetCost_pos m).le)
      _ = _ := by simp [majorant, rpow_zero, mul_one, pow_mul]; ring

theorem local_signed_quotient {β} (hw : ∀ n x, x ∈ s.domain → 0 < w n x)
    (hg : LocalJets s w 0 K g) (hr : LocalJets s w β K r)
    {c} (hc : 0 < c)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → c * w n x ≤ g n i x) :
    LocalJets s (fun n x => sqrt (w n x)) β K
      (fun n i x => r n i x / (2 * sqrt (g n i x))) := by
  apply local_of_eq (by simpa [zero_add] using (local_band_smul (local_signed_quotient_zero hw hg (show LocalJets s w 0 K (fun n i x => s.epsilon n ^ (-β) * r n i x) by
        simpa [smul_eq_mul, add_neg_cancel] using
          local_band_smul hr (bandBound_rpow s (-β)) (fun n x hx => (hw n x hx).le)) hc hl)
      (bandBound_rpow s β) (fun _ _ _ => sqrt_nonneg _)))
  intro n i x
  simp [smul_eq_mul, ← mul_div_assoc, ← mul_assoc, ← rpow_add (s.epsilon_pos n),
    add_neg_cancel, rpow_zero, one_mul]

end LocalQuotient

/-! ## Cramer's actual solve, uniformly on the native cells -/

abbrev Mat2 := SignedWaveUpdate.Mat2
abbrev Vec2 := SignedWaveUpdate.Vec2
abbrev Space := ProblemStatement.Space

/-- Only primitive matrix/target jets and zeroth-order margins occur here.
There is no inverse-jet or signed-output estimate in this record. -/
structure NativeCovariance (s : StripData D) (K : ℕ → I → Set D)
    (H : I → ℕ → D → Mat2) (T : I → ℕ → D → Vec2) where
  matrix_jets : ∀ a b, LocalJets s (fun _ _ => 1) 0 K (fun n i x => H i n x a b)
  target_jets : ∀ a, LocalJets s (fun _ x => s.zeta x) 0 K (fun n i x => T i n x a)
  zeta_pos : ∀ x ∈ s.domain, 0 < s.zeta x
  determinantGap : ℝ
  entryBound : ℝ
  primaryLower : ℝ
  gap_pos : 0 < determinantGap
  entry_one : 1 ≤ entryBound
  lower_pos : 0 < primaryLower
  determinant : ∀ n i x, x ∈ s.domain → x ∈ K n i →
    determinantGap ≤ |(PrimaryPulseBounds.normalizedMatrix (sqrt (s.slow n)) (H i n x)).det|
  entries : ∀ n i x, x ∈ s.domain → x ∈ K n i → ∀ a b,
    |sqrt (s.slow n) * H i n x a b| ≤ entryBound
  lower : ∀ n i x, x ∈ s.domain → x ∈ K n i → ∀ j,
    primaryLower * s.zeta x ≤ SmoothCovariance.weights (H i n x) (T i n x) j

namespace NativeCovariance

variable {s : StripData D} {K : ℕ → I → Set D}
  {H : I → ℕ → D → Mat2} {T : I → ℕ → D → Vec2} (h : NativeCovariance s K H T)

include h

theorem det_nonzero n i {x} (hx : x ∈ s.domain) (hi : x ∈ K n i) :
    (H i n x).det ≠ 0 := by
  intro he
  have hh := h.determinant n i x hx hi
  rw [PrimaryPulseBounds.normalizedMatrix_det, he, mul_zero, abs_zero] at hh
  exact (not_le_of_gt h.gap_pos) hh

theorem det_eventually n i {x} (hx : x ∈ s.domain) (hi : x ∈ K n i) :
    ∀ᶠ y in 𝓝 x, (H i n y).det ≠ 0 := by
  exact (show ContDiffAt ℝ ∞ (fun y => (H i n y).det) x by
      simpa [Matrix.det_fin_two] using
        (((h.matrix_jets 0 0).smooth n i x hx hi).mul ((h.matrix_jets 1 1).smooth n i x hx hi)).sub
          (((h.matrix_jets 0 1).smooth n i x hx hi).mul ((h.matrix_jets 1 0).smooth n i x hx hi))).continuousAt.eventually
    (isOpen_ne.mem_nhds (h.det_nonzero n i hx hi))

theorem weights_jets {R : I → ℕ → D → Vec2} {w} {β}
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hR : ∀ a, LocalJets s w β K (fun n i x => R i n x a)) j :
    LocalJets s w β K (fun n i x => SmoothCovariance.weights (H i n x) (R i n x) j) := by
  have h1 : ∀ (_ : ℕ) (x : D), x ∈ s.domain → 0 ≤ (1 : ℝ) := fun _ _ _ => zero_le_one
  have hr : LocalJets s (fun _ _ => 1) 0 K (fun n _ (_ : D) => sqrt (s.slow n)) :=
    LocalJets.of_memClass (CurlClassBounds.polynomialJets_unweighted (PrimaryPulseBounds.sqrt_slow_polynomial s))
  have hN (a b : Fin 2) := local_coeff_mul hr (h.matrix_jets a b) h1
  have hC (a b k : Fin 2) := local_coeff_mul (h.matrix_jets a b) (hR k) hw
  apply local_congr (local_coeff_mul (local_coeff_mul (local_coeff_mul hr hr h1) (local_inv (show LocalJets s (fun _ _ => 1) 0 K
      (fun n i x => (PrimaryPulseBounds.normalizedMatrix (sqrt (s.slow n)) (H i n x)).det) by
      simpa [Matrix.det_fin_two, PrimaryPulseBounds.normalizedMatrix] using
        local_sub (local_coeff_mul (hN 0 0) (hN 1 1) h1)
          (local_coeff_mul (hN 0 1) (hN 1 0) h1) h1) h.gap_pos h.determinant (show ∀ n i x, x ∈ s.domain → x ∈ K n i →
      |(PrimaryPulseBounds.normalizedMatrix (sqrt (s.slow n)) (H i n x)).det| ≤ 2 * h.entryBound ^ 2 by
      intro n i x hx hi
      simp [Matrix.det_fin_two, PrimaryPulseBounds.normalizedMatrix]
      apply (abs_sub _ _).trans
      have hA := mul_le_mul (h.entries n i x hx hi 0 0) (h.entries n i x hx hi 1 1)
        (abs_nonneg _) (zero_le_one.trans h.entry_one)
      have hB := mul_le_mul (h.entries n i x hx hi 0 1) (h.entries n i x hx hi 1 0)
        (abs_nonneg _) (zero_le_one.trans h.entry_one)
      simp [abs_mul] at hA hB ⊢
      linarith)) h1) (show LocalJets s w β K (fun n i x => SmoothCovariance.cramerNumerator (H i n x) (R i n x) j) by
      fin_cases j
      · have hh := local_sub (hC 1 1 0) (hC 0 1 1) hw
        simp [mul_comm] at hh ⊢
        exact hh
      · have hh := local_sub (hC 0 0 1) (hC 1 0 0) hw
        simp [mul_comm] at hh ⊢
        exact hh) hw)
  intro n i x hx hi
  filter_upwards [h.det_eventually n i hx hi] with y hy
  simpa [pow_two] using (PrimaryPulseBounds.weights_eq_normalized
    (sqrt (s.slow n)) (H i n y) (R i n y)
    (sqrt_pos.2 (zero_lt_one.trans_le (s.one_le_slow n))).ne' hy j).symm

theorem increment_jets {R : I → ℕ → D → Vec2} {β}
    (hR : ∀ a, LocalJets s (fun _ x => s.zeta x) β K (fun n i x => R i n x a)) j :
    LocalJets s (fun _ x => sqrt (s.zeta x)) β K
      (fun n i x => SignedCovariance.increment (H i n x) (T i n x) (R i n x) j) := by
  apply local_congr (local_signed_quotient (fun _ x hx => h.zeta_pos x hx) (h.weights_jets (fun _ x hx => s.zeta_nonneg x hx) h.target_jets j) (h.weights_jets (fun _ x hx => s.zeta_nonneg x hx) hR j) h.lower_pos
      (fun n i x hx hi => h.lower n i x hx hi j))
  intro n i x hx hi
  filter_upwards [h.det_eventually n i hx hi] with y hy
  simp [SignedCovariance.increment, SmoothCovariance.amplitudes,
    SmoothCovariance.inverse_formula _ _ hy]

end NativeCovariance

/-! ## The literal signed amplitude and homogeneous pressure -/

section SignedAmplitude

variable {s : StripData D} {K : ℕ → I → Set D}
  {H : I → ℕ → D → Mat2} {T R : I → ℕ → D → Vec2}
  {mask : I → ℕ → D → ℝ} {v : I → ℕ → D → Space}
  {W : ℕ → D → ℝ} {β : ℝ}

theorem signedScalar_jets (h : NativeCovariance s K H T)
    (hR : ∀ a, LocalJets s (fun _ x => s.zeta x) β K (fun n i x => R i n x a))
    (hm : LocalJets s (fun _ _ => 1) 0 K (fun n i => mask i n)) j :
    LocalJets s (fun _ x => sqrt (s.zeta x)) (β + 1 / 2) K
      (fun n i => SignedWaveUpdate.signedScalar s (H i) (T i) (R i) (mask i) j n) := by
  apply local_of_eq (local_band_smul (local_coeff_mul hm (h.increment_jets hR j) (fun _ _ _ => sqrt_nonneg _)) (bandBound_rpow s (1 / 2)) (fun _ _ _ => sqrt_nonneg _))
  intro n i x
  simp only [SignedWaveUpdate.signedScalar, ← sqrt_eq_rpow]
  ring

theorem signedVector_jets (h : NativeCovariance s K H T)
    (hR : ∀ a, LocalJets s (fun _ x => s.zeta x) β K (fun n i x => R i n x a))
    (hm : LocalJets s (fun _ _ => 1) 0 K (fun n i => mask i n))
    (hv : LocalJets s W 0 K (fun n i => v i n))
    (hW : ∀ n x, x ∈ s.domain → 0 ≤ W n x) j :
    LocalJets s (fun n x => sqrt (s.zeta x) * W n x) (β + 1 / 2) K
      (fun n i => SignedWaveUpdate.signedVector s (H i) (T i) (R i) (mask i) (v i) j n) := by
  have hh := (signedScalar_jets h hR hm j).bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun _ _ _ => sqrt_nonneg _) hW
  simp [add_zero] at hh ⊢
  exact hh

end SignedAmplitude

section Pressure

open scoped InnerProductSpace

variable {s : StripData D} {K : ℕ → I → Set D} {w : ℕ → D → ℝ} {α : ℝ}

theorem local_inner {u v : ℕ → I → D → Space}
    (hu : LocalJets s (fun _ _ => 1) 0 K u) (hv : LocalJets s w α K v)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w α K (fun n i x => ⟪u n i x, v n i x⟫_ℝ) := by
  have hh := hu.bilinear hv (innerSL ℝ) (fun _ _ _ => zero_le_one) hw
  simp [one_mul, zero_add] at hh
  exact hh

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem local_normalInverse {N : ℕ → I → D → Space}
    (hN : LocalJets s (fun _ _ => 1) 0 K N) {b M} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖N n i x‖)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → ‖N n i x‖ ≤ M) :
    LocalJets s (fun _ _ => 1) 0 K (fun n i x => (‖N n i x‖ ^ 2)⁻¹) := by
  apply local_inv (show LocalJets s (fun _ _ => 1) 0 K (fun n i x => ‖N n i x‖ ^ 2) by simpa [real_inner_self_eq_norm_sq] using local_inner hN hN (fun _ _ _ => zero_le_one)) (sq_pos_of_pos hb)
  · intro n i x hx hi
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ hb.le (norm_nonneg _)).2 (hl n i x hx hi)
  · intro n i x hx hi
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hu n i x hx hi))).2 (hu n i x hx hi)

theorem local_pressureCoefficient {N Ndot u}
    {A : ℕ → I → D → Space →L[ℝ] Space}
    (hN : LocalJets s (fun _ _ => 1) 0 K N)
    (hNdot : LocalJets s (fun _ _ => 1) 0 K Ndot)
    (hA : LocalJets s (fun _ _ => 1) 0 K A)
    (ha : LocalJets s w α K u) (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖N n i x‖)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → ‖N n i x‖ ≤ M) :
    LocalJets s w α K (fun n i x => TangentProjection.pressureCoefficient
      (N n i x) (Ndot n i x) (u n i x) (A n i x (u n i x)) 0) := by
  simpa [TangentProjection.pressureCoefficient, inner_zero_right, add_zero,
    real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm] using (local_coeff_mul (local_normalInverse hN hb hl hu) (local_sub (local_inner hN (show LocalJets s w α K (fun n i x => A n i x (u n i x)) by
        have hh := hA.bilinear ha (ContinuousLinearMap.apply ℝ Space).flip (fun _ _ _ => zero_le_one) hw
        simp [one_mul, zero_add] at hh
        exact hh) hw) (local_inner hNdot ha hw) hw) hw)

theorem local_projectedPressure {N Ndot u : ℕ → I → D → Space}
    {A : ℕ → I → D → Space →L[ℝ] Space} {frequency : I → ℕ → ℝ}
    (hN : LocalJets s (fun _ _ => 1) 0 K N)
    (hNdot : LocalJets s (fun _ _ => 1) 0 K Ndot)
    (hA : LocalJets s (fun _ _ => 1) 0 K A)
    (ha : LocalJets s w α K u) (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M} (hb : 0 < b)
    (hl : ∀ n i x, x ∈ s.domain → x ∈ K n i → b ≤ ‖N n i x‖)
    (hu : ∀ n i x, x ∈ s.domain → x ∈ K n i → ‖N n i x‖ ≤ M)
    (hK : UniformPrimaryWeights.UniformBandBound s (1 / 2) (fun i n => 1 / frequency i n)) :
    LocalJets s w (α + 1 / 2) K (fun n i => ParticularWaveBounds.projectedPressure
      (frequency i n) (N n i) (Ndot n i) (u n i) (fun x => A n i x (u n i x)) (fun _ => 0)) := by
  apply local_of_eq (local_indexed_band_smul ((local_pressureCoefficient hN hNdot hA ha hw hb hl hu).map
      (Complex.I • Complex.ofRealCLM)) hK hw)
  intro n i x
  simp [ParticularWaveBounds.projectedPressure, _root_.smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, div_eq_mul_inv, mul_comm, mul_one, Complex.ofReal_inv]

end Pressure

section ActualCoefficients

variable {s : StripData D} {K : ℕ → I → Set D}
  {a : I → LinearWaveBounds.WaveCoefficients D}
  {d : I → LinearWaveBounds.GraphDirections D}
  {H : I → ℕ → D → Mat2} {T R : I → ℕ → D → Vec2}
  {mask : I → ℕ → D → ℝ} {v Ndot : I → ℕ → D → Space}
  {A : I → ℕ → D → Space →L[ℝ] Space} {W : ℕ → D → ℝ} {β : ℝ}

end ActualCoefficients

/-! ## Uniformity in an external label as well as the native copy -/

section UniformLabels

variable {L : Type} {s : StripData D} {α : ℝ}
  {w : L → ℕ → D → ℝ} {K : L → ℕ → I → Set D}
  {f : L → ℕ → I → D → E}

/-- Reindexing the discrete band/label pair preserves the actual spatial
derivatives and the full inverse-edge majorant. -/
theorem local_pull (hf : UniformLocalJets s w α K f) e :
    LocalJets (UniformPrimaryWeights.reindexedStrip s e)
      (fun k => w (e k).2 (e k).1) α (fun k => K (e k).2 (e k).1)
      (fun k => f (e k).2 (e k).1) := by
  refine ⟨fun k => hf.smooth (e k).2 (e k).1, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun k => hb (e k).2 (e k).1⟩

/-- Surjectivity recovers all labels with the same constants. A collection
of separately bounded label outputs would not suffice here. -/
theorem uniform_local_of_pull {e} (he : Surjective e)
    (hf : LocalJets (UniformPrimaryWeights.reindexedStrip s e)
      (fun k => w (e k).2 (e k).1) α (fun k => K (e k).2 (e k).1)
      (fun k => f (e k).2 (e k).1)) : UniformLocalJets s w α K f := by
  refine ⟨?_, ?_⟩
  · intro l n i x hx hi
    obtain ⟨k, hk⟩ := he (n, l)
    have hi' : x ∈ K (e k).2 (e k).1 i := by simpa [hk] using hi
    simpa [hk] using hf.smooth k i x hx hi'
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bounds m
    refine ⟨C, hC, p, ?_⟩
    intro l n i x hx hi j hj
    obtain ⟨k, hk⟩ := he (n, l)
    simpa [majorant, UniformPrimaryWeights.reindexedStrip, StripData.growth, hk] using (hb k i x hx (show x ∈ K (e k).2 (e k).1 i by simpa [hk] using hi) j hj)

theorem uniform_smul [Countable L] [Nonempty L] {r : L → ℕ → I → D → ℝ}
    (hr : UniformLocalJets s (fun _ _ _ => 1) 0 K r)
    (hf : UniformLocalJets s w α K f)
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x) :
    UniformLocalJets s w α K (fun l n i x => r l n i x • f l n i x) := by
  apply uniform_local_of_pull (UniformPrimaryWeights.enumeration_surjective L)
  exact (local_pull hr (UniformPrimaryWeights.enumeration L)).smul
    (local_pull hf (UniformPrimaryWeights.enumeration L))
    (fun k => hw (UniformPrimaryWeights.enumeration L k).2 (UniformPrimaryWeights.enumeration L k).1)

end UniformLabels

/-- Primitive covariance data with one determinant gap, entry bound,
positive weight margin, and finite-jet constants for all external labels. -/
structure UniformNativeCovariance {L : Type} (s : StripData D)
    (K : L → ℕ → I → Set D) (H : L → I → ℕ → D → Mat2)
    (T : L → I → ℕ → D → Vec2) where
  matrix_jets : ∀ a b, UniformLocalJets s (fun _ _ _ => 1) 0 K (fun l n i x => H l i n x a b)
  target_jets : ∀ a, UniformLocalJets s (fun _ _ x => s.zeta x) 0 K (fun l n i x => T l i n x a)
  zeta_pos : ∀ x ∈ s.domain, 0 < s.zeta x
  determinantGap : ℝ
  entryBound : ℝ
  primaryLower : ℝ
  gap_pos : 0 < determinantGap
  entry_one : 1 ≤ entryBound
  lower_pos : 0 < primaryLower
  determinant : ∀ l n i x, x ∈ s.domain → x ∈ K l n i →
    determinantGap ≤ |(PrimaryPulseBounds.normalizedMatrix (sqrt (s.slow n)) (H l i n x)).det|
  entries : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ∀ a b,
    |sqrt (s.slow n) * H l i n x a b| ≤ entryBound
  lower : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ∀ j,
    primaryLower * s.zeta x ≤ SmoothCovariance.weights (H l i n x) (T l i n x) j

namespace UniformNativeCovariance
open scoped InnerProductSpace

variable {L : Type} {s : StripData D} {K : L → ℕ → I → Set D}
  {H : L → I → ℕ → D → Mat2} {T : L → I → ℕ → D → Vec2}

noncomputable def pull (h : UniformNativeCovariance s K H T) (e : ℕ → ℕ × L) :
    NativeCovariance (UniformPrimaryWeights.reindexedStrip s e)
      (fun k => K (e k).2 (e k).1) (fun i k => H (e k).2 i (e k).1)
      (fun i k => T (e k).2 i (e k).1) where
  matrix_jets a b := local_pull (h.matrix_jets a b) e
  target_jets a := local_pull (h.target_jets a) e
  zeta_pos := h.zeta_pos
  determinantGap := h.determinantGap
  entryBound := h.entryBound
  primaryLower := h.primaryLower
  gap_pos := h.gap_pos
  entry_one := h.entry_one
  lower_pos := h.lower_pos
  determinant k := h.determinant (e k).2 (e k).1
  entries k := h.entries (e k).2 (e k).1
  lower k := h.lower (e k).2 (e k).1

end UniformNativeCovariance

section UniformActualCoefficients

variable {L : Type} [Countable L] [Nonempty L]
  {s : StripData D} {K : L → ℕ → I → Set D}
  {a : L → I → LinearWaveBounds.WaveCoefficients D}
  {d : L → I → LinearWaveBounds.GraphDirections D}
  {H : L → I → ℕ → D → Mat2} {T R : L → I → ℕ → D → Vec2}
  {mask : L → I → ℕ → D → ℝ} {v Ndot : L → I → ℕ → D → Space}
  {A : L → I → ℕ → D → Space →L[ℝ] Space} {W : L → ℕ → D → ℝ} {β : ℝ}

/-- The amplitude and projected-pressure estimates are simultaneous in
all spatial labels, all bands and all lattice copies. Label-dependent
envelopes are retained. -/
theorem uniform_coefficients_jets (h : UniformNativeCovariance s K H T)
    (hR : ∀ q, UniformLocalJets s (fun _ _ x => s.zeta x) β K (fun l n i x => R l i n x q))
    (hm : UniformLocalJets s (fun _ _ _ => 1) 0 K (fun l n i => mask l i n))
    (hv : UniformLocalJets s W 0 K (fun l n i => v l i n))
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (hN : UniformLocalJets s (fun _ _ _ => 1) 0 K (fun l n i => (a l i).normal s (d l i) n))
    (hNdot : UniformLocalJets s (fun _ _ _ => 1) 0 K (fun l n i => Ndot l i n))
    (hA : UniformLocalJets s (fun _ _ _ => 1) 0 K (fun l n i => A l i n))
    {b M} (hb : 0 < b)
    (hl : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → b ≤ ‖(a l i).normal s (d l i) n x‖)
    (hu : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ‖(a l i).normal s (d l i) n x‖ ≤ M)
    (hK : UniformPrimaryWeights.UniformBandBound s (1 / 2)
      (fun li : L × I => fun n => 1 / (a li.1 li.2).frequency n)) j :
    UniformLocalJets s (fun l n x => sqrt (s.zeta x) * W l n x) (β + 1 / 2) K
      (fun l n i => (SignedWaveUpdate.coefficients (a l i) s (d l i) (H l i) (T l i) (R l i)
        (mask l i) (v l i) (Ndot l i) (A l i) j).amplitude n) ∧
    UniformLocalJets s (fun l n x => sqrt (s.zeta x) * W l n x) (β + 1) K
      (fun l n i => (SignedWaveUpdate.coefficients (a l i) s (d l i) (H l i) (T l i) (R l i)
        (mask l i) (v l i) (Ndot l i) (A l i) j).pressure n) := by
  let e := UniformPrimaryWeights.enumeration L
  have he : Surjective e := UniformPrimaryWeights.enumeration_surjective L
  have hs := signedVector_jets (h.pull e) (fun q => local_pull (hR q) e)
    (local_pull hm e) (local_pull hv e) (fun k => hW (e k).2 (e k).1) j
  have hp := local_projectedPressure (local_pull hN e) (local_pull hNdot e)
    (local_pull hA e) hs
    (fun k x hx => mul_nonneg (sqrt_nonneg _) (hW (e k).2 (e k).1 x hx)) hb
    (fun k => hl (e k).2 (e k).1) (fun k => hu (e k).2 (e k).1) (show UniformPrimaryWeights.UniformBandBound
      (UniformPrimaryWeights.reindexedStrip s e) (1 / 2)
      (fun i k => 1 / (a (e k).2 i).frequency (e k).1) by
        obtain ⟨C, hC, p, hc⟩ := hK
        exact ⟨C, hC, p, fun i k => hc ((e k).2, i) (e k).1⟩)
  constructor <;> apply uniform_local_of_pull he
  · exact hs.map CurlClassBounds.complexify
  · simp only [show β + 1 / 2 + 1 / 2 = β + 1 by ring] at hp
    exact hp

end UniformActualCoefficients

end NavierStokes.SignedCopyBounds
