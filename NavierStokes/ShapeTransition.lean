module

public import NavierStokes.OutgoingSchedule
public import NavierStokes.ParametricFlatFactor
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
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
public import Init.TacticsExtra
public import Std.Data.DTreeMap.Internal.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import NavierStokes.SmoothParameterIntegral
open Real

@[expose] public section

/-!
# The explicit shape transition and its reset-prefix debts

The cutoff and target shape are the actual functions from `OutgoingSchedule`.
Input field bounds are pointwise bounds, not assumptions on the five row debts.
All constants in the estimates may be chosen before the final large `C`.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.ShapeTransition
open scoped Topology ContDiff BigOperators

noncomputable def logShape (eta : ℝ) : ℝ := log (OutgoingSchedule.shape eta)

theorem logShape_contDiff : ContDiff ℝ ∞ logShape :=
  OutgoingSchedule.shape_contDiff.log (fun eta => (OutgoingSchedule.shape_pos eta).ne')

noncomputable def blend (T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - OutgoingSchedule.sigma (p.1 / T)) * li p.2 +
    OutgoingSchedule.sigma (p.1 / T) * logShape p.2

noncomputable def logProfile (C T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -log C + p.1 / 10 + blend T li p

noncomputable def amplitude (T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  exp (p.1 / 10 + blend T li p)

noncomputable def angular (C T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  exp (logProfile C T li p)

noncomputable def axial (Gi : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Gi p.2

theorem blend_contDiff T {li} (hli : ContDiff ℝ ∞ li) :
    ContDiff ℝ ∞ (blend T li) :=
  ((contDiff_const.sub (OutgoingSchedule.sigma_contDiff.comp
    (contDiff_fst.div_const T))).mul (hli.comp contDiff_snd)).add
      ((OutgoingSchedule.sigma_contDiff.comp (contDiff_fst.div_const T)).mul
        (logShape_contDiff.comp contDiff_snd))

theorem logProfile_contDiff C T {li} (hli : ContDiff ℝ ∞ li) :
    ContDiff ℝ ∞ (logProfile C T li) :=
  (contDiff_const.add (contDiff_fst.div_const 10)).add (blend_contDiff T hli)

theorem amplitude_contDiff T {li} (hli : ContDiff ℝ ∞ li) :
    ContDiff ℝ ∞ (amplitude T li) :=
  ((contDiff_fst.div_const 10).add (blend_contDiff T hli)).exp

theorem angular_contDiff C T {li} (hli : ContDiff ℝ ∞ li) :
    ContDiff ℝ ∞ (angular C T li) := (logProfile_contDiff C T hli).exp

theorem angular_eq_inv_mul {C} (hC : 0 < C) T li
    p : angular C T li p = C⁻¹ * amplitude T li p := by
  unfold angular logProfile amplitude
  rw [show -log C + p.1 / 10 + blend T li p =
    -log C + (p.1 / 10 + blend T li p) by ring,
    exp_add, exp_neg, exp_log hC]

/-! Smoothness above and exact equalities on both closed half-lines give the
actual smooth gluing. The following statement records all radial jets on the
open constant-profile regions as well. -/

/-! ## A duration chosen before `C` -/

theorem sigma_deriv_bounded :
    ∃ K, 0 ≤ K ∧ ∀ x, |deriv OutgoingSchedule.sigma x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (OutgoingSchedule.sigma_contDiff.continuous_deriv (by simp)).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x < 0
  · simp [(fun {x : ℝ} (hx : x < 0) ↦ show deriv OutgoingSchedule.sigma x = 0 by
      have he : OutgoingSchedule.sigma =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [eventually_lt_nhds hx] with y hy
        exact OutgoingSchedule.sigma_zero hy.le
      rw [he.deriv_eq]
      exact deriv_const x 0) hx]
  by_cases hx' : 1 < x
  · simp [(fun {x : ℝ} hx ↦ show deriv OutgoingSchedule.sigma x = 0 by
      have he : OutgoingSchedule.sigma =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        exact OutgoingSchedule.sigma_one hy.le
      rw [he.deriv_eq]
      exact deriv_const x 1) hx']
  exact (show |deriv OutgoingSchedule.sigma x| ≤ K from
    hK x ⟨le_of_not_gt hx, le_of_not_gt hx'⟩).trans (le_max_left _ _)

noncomputable def logarithmicSlope (T : ℝ) (li : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  3 / 5 + deriv OutgoingSchedule.sigma (p.1 / T) / T * (logShape p.2 - li p.2)

attribute [local simp] div_eq_mul_inv

theorem logProfile_hasDerivAt C T li y eta :
    HasDerivAt (fun s => logProfile C T li (s, eta))
      (logarithmicSlope T li (y, eta) - 1 / 2) y := by
  have hc : HasDerivAt (fun s => OutgoingSchedule.sigma (s / T))
      (deriv OutgoingSchedule.sigma (y / T) / T) y := by
    convert! ((OutgoingSchedule.sigma_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt : HasDerivAt OutgoingSchedule.sigma (deriv OutgoingSchedule.sigma (y / T)) (y / T)).comp y ((hasDerivAt_id y).div_const T) using 1 ; simp
  have h := ((hasDerivAt_const y (-log C)).add ((hasDerivAt_id y).div_const 10)).add
    ((((hasDerivAt_const y 1).sub hc).mul_const (li eta)).add (hc.mul_const (logShape eta)))
  convert! h using 1 ; dsimp [logProfile, blend, logarithmicSlope] ; ring

theorem logarithmicSlope_eq C T li y eta :
    logarithmicSlope T li (y, eta) =
      1 / 2 + deriv (fun s => logProfile C T li (s, eta)) y := by
  rw [(logProfile_hasDerivAt C T li y eta).deriv]
  ring

theorem logarithmicSlope_bounds {T K B} {li}
    (hT : 0 < T) (hK : 0 ≤ K) (_ : 0 ≤ B)
    (hSigma : ∀ x, |deriv OutgoingSchedule.sigma x| ≤ K)
    (hDuration : 20 * K * B ≤ T) {y eta}
    (hData : |logShape eta - li eta| ≤ B) :
    11 / 20 ≤ logarithmicSlope T li (y, eta) ∧
      logarithmicSlope T li (y, eta) ≤ 13 / 20 := by
  have hb : |deriv OutgoingSchedule.sigma (y / T) / T * (logShape eta - li eta)| ≤
      1 / 20 := by
    rw [abs_mul, abs_div, abs_of_pos hT]
    calc
      _ ≤ (K / T) * B := mul_le_mul (div_le_div_of_nonneg_right (hSigma _) hT.le)
        hData (abs_nonneg _) (div_nonneg hK hT.le)
      _ ≤ 1 / 20 := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hT).2 (by linarith)
  have hab := abs_le.1 hb
  dsimp [logarithmicSlope]
  constructor <;> linarith

theorem exists_duration B (hB : 0 ≤ B) :
    ∃ T, 0 < T ∧ ∀ (li : ℝ → ℝ) (C y eta : ℝ),
      |logShape eta - li eta| ≤ B →
      11 / 20 ≤ 1 / 2 + deriv (fun s => logProfile C T li (s, eta)) y ∧
      1 / 2 + deriv (fun s => logProfile C T li (s, eta)) y ≤ 13 / 20 := by
  obtain ⟨K, hK, hA⟩ := sigma_deriv_bounded
  refine ⟨1 + 20 * K * B, by positivity, fun li C y eta hC => ?_⟩
  rw [← logarithmicSlope_eq C]
  exact logarithmicSlope_bounds (by positivity) hK hB hA (by linarith) hC

theorem blend_abs_le {T B} {li} {y eta}
    (hli : |li eta| ≤ B) (hf : |logShape eta| ≤ B) : |blend T li (y, eta)| ≤ B := by
  have hs0 := OutgoingSchedule.sigma_nonneg (y / T)
  have hs1 := OutgoingSchedule.sigma_le_one (y / T)
  calc
    _ ≤ |(1 - OutgoingSchedule.sigma (y / T)) * li eta| +
        |OutgoingSchedule.sigma (y / T) * logShape eta| := abs_add_le _ _
    _ = (1 - OutgoingSchedule.sigma (y / T)) * |li eta| +
        OutgoingSchedule.sigma (y / T) * |logShape eta| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1), abs_of_nonneg hs0]
    _ ≤ (1 - OutgoingSchedule.sigma (y / T)) * B +
        OutgoingSchedule.sigma (y / T) * B := add_le_add
      (mul_le_mul_of_nonneg_left hli (sub_nonneg.2 hs1))
      (mul_le_mul_of_nonneg_left hf hs0)
    _ = B := by ring

/-! ## Uniform finite parameter jets from the input jets -/

theorem blend_iteratedDeriv T y {li} (hli : ContDiff ℝ ∞ li)
    n eta :
    iteratedDeriv n (fun e => blend T li (y, e)) eta =
      (1 - OutgoingSchedule.sigma (y / T)) * iteratedDeriv n li eta +
        OutgoingSchedule.sigma (y / T) * iteratedDeriv n logShape eta := by
  change iteratedDeriv n (((1 - OutgoingSchedule.sigma (y / T)) * li ·) +
    (OutgoingSchedule.sigma (y / T) * logShape ·)) eta = _
  rw [iteratedDeriv_add
    ((contDiff_const.mul hli).of_le (WithTop.coe_le_coe.2 (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    ((contDiff_const.mul logShape_contDiff).of_le
      (WithTop.coe_le_coe.2 (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt,
    iteratedDeriv_const_mul _ (hli.of_le
      (WithTop.coe_le_coe.2 (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt,
    iteratedDeriv_const_mul _ (logShape_contDiff.of_le
      (WithTop.coe_le_coe.2 (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt]

theorem convex_abs_le {s a b B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : |a| ≤ B) (hb : |b| ≤ B) : |(1 - s) * a + s * b| ≤ B := by
  calc
    _ ≤ |(1 - s) * a| + |s * b| := abs_add_le _ _
    _ = (1 - s) * |a| + s * |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1), abs_of_nonneg hs0]
    _ ≤ (1 - s) * B + s * B := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hs1))
      (mul_le_mul_of_nonneg_left hb hs0)
    _ = B := by ring

theorem blend_jet_bound T y {li} (hli : ContDiff ℝ ∞ li)
    n {eta B} (hl : |iteratedDeriv n li eta| ≤ B)
    (hf : |iteratedDeriv n logShape eta| ≤ B) :
    |iteratedDeriv n (fun e => blend T li (y, e)) eta| ≤ B := by
  rw [blend_iteratedDeriv T y hli]
  exact convex_abs_le (OutgoingSchedule.sigma_nonneg _) (OutgoingSchedule.sigma_le_one _) hl hf

theorem amplitude_jet_bound {T y B} {li} (hli : ContDiff ℝ ∞ li)
    (hB : 1 ≤ B) (hy : y ≤ T) n eta
    (hl : ∀ i ≤ n, |iteratedDeriv i li eta| ≤ B)
    (hf : ∀ i ≤ n, |iteratedDeriv i logShape eta| ≤ B) :
    |iteratedDeriv n (fun e => amplitude T li (y, e)) eta| ≤
      n.factorial * exp (T / 10 + B) * B ^ n := by
  let q : ℝ → ℝ := fun e => y / 10 + blend T li (y, e)
  have hq : ContDiff ℝ ∞ q := contDiff_const.add
    ((blend_contDiff T hli).comp (contDiff_const.prodMk contDiff_id))
  have hD : q eta ≤ T / 10 + B := add_le_add
    (div_le_div_of_nonneg_right hy (by norm_num))
    ((le_abs_self _).trans (blend_abs_le (hl 0 (Nat.zero_le _)) (hf 0 (Nat.zero_le _))))
  have hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i exp (q eta)‖ ≤ exp (T / 10 + B) := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [(show iteratedDeriv i exp = exp by simpa using iteratedDeriv_exp_const_mul i 1), norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 hD
  have hA : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i q eta‖ ≤ B ^ i := by
    intro i hi hin
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_abs]
    change |iteratedDeriv i (fun e => y / 10 + blend T li (y, e)) eta| ≤ B ^ i
    rw [iteratedDeriv_const_add (by omega : 0 < i)]
    exact (blend_jet_bound T y hli i (hl i hin) (hf i hin)).trans
      (le_self_pow₀ hB (by omega))
  have h := norm_iteratedFDeriv_comp_le contDiff_exp hq
    (WithTop.coe_le_coe.2 (show (n : ℕ∞) ≤ ⊤ from le_top))
    eta hC hA
  simpa [comp_def, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    norm_eq_abs, amplitude, q] using h

theorem angular_iteratedDeriv {C} (hC : 0 < C) T y
    {li} (hli : ContDiff ℝ ∞ li) n eta :
    iteratedDeriv n (fun e => angular C T li (y, e)) eta =
      C⁻¹ * iteratedDeriv n (fun e => amplitude T li (y, e)) eta := by simp_all [angular_eq_inv_mul, iteratedDeriv_const_mul, amplitude_contDiff, contDiff_id, WithTop.coe_le_coe, le_top]

theorem angular_jet_bound {C T y B} (hC : 0 < C)
    {li} (hli : ContDiff ℝ ∞ li) (hB : 1 ≤ B) (hy : y ≤ T)
    n eta
    (hl : ∀ i ≤ n, |iteratedDeriv i li eta| ≤ B)
    (hf : ∀ i ≤ n, |iteratedDeriv i logShape eta| ≤ B) :
    |iteratedDeriv n (fun e => angular C T li (y, e)) eta| ≤
      (n.factorial * exp (T / 10 + B) * B ^ n) / C := by
  rw [angular_iteratedDeriv hC T y hli, abs_mul, abs_inv, abs_of_pos hC]
  simpa [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left (amplitude_jet_bound hli hB hy n eta hl hf) (inv_nonneg.2 hC.le)

/-! ## The reset clock and exact ideal matching -/

noncomputable def resetRadius (Xi C P : ℝ) : ℝ := Xi * (C * P) ^ 10

noncomputable def separation (T C P : ℝ) : ℝ := exp T / (C * P) ^ 10

noncomputable def resetClock (C P y : ℝ) : ℝ := y - 10 * log (C * P)

noncomputable def idealAngular (P : ℝ) (p : ℝ × ℝ) : ℝ :=
  P * OutgoingSchedule.shape p.2 * exp (p.1 / 10)

theorem angular_after_reset_clock {C P T y} (hC : 0 < C) (hP : 0 < P)
    (hT : 0 < T) (hy : T ≤ y) li eta :
    angular C T li (y, eta) = idealAngular P (resetClock C P y, eta) := by
  rw [(fun {C T y : ℝ} (hC : 0 < C) (hT : 0 < T) (hy : T ≤ y)
      li eta ↦ show angular C T li (y, eta) = C⁻¹ * exp (y / 10) * OutgoingSchedule.shape eta by
      rw [angular_eq_inv_mul hC]
      have exp_logShape (eta : ℝ) : exp (logShape eta) = OutgoingSchedule.shape eta := exp_log (OutgoingSchedule.shape_pos eta)
      simp only [amplitude, blend,
        OutgoingSchedule.sigma_one ((le_div_iff₀ hT).2 (by simpa using hy)),
        sub_self, zero_mul, one_mul, zero_add, exp_add, exp_logShape]
      ring) hC hT hy]
  have he : exp (resetClock C P y / 10) = exp (y / 10) / (C * P) := by
    rw [resetClock, show (y - 10 * log (C * P)) / 10 =
      y / 10 - log (C * P) by ring, exp_sub, exp_log (mul_pos hC hP)]
  dsimp only [idealAngular]
  rw [he]
  field_simp [hC.ne', hP.ne']

theorem separation_pos T {C P} (hC : 0 < C) (hP : 0 < P) :
    0 < separation T C P := div_pos (exp_pos _) (pow_pos (mul_pos hC hP) _)

theorem resetRadius_mul_separation Xi T C P (hCP : C * P ≠ 0) :
    resetRadius Xi C P * separation T C P = Xi * exp T := by
  unfold resetRadius separation
  field_simp [(mul_ne_zero_iff.1 hCP).1, (mul_ne_zero_iff.1 hCP).2]

theorem separation_tendsto T {P} (_ : P ≠ 0) :
    Tendsto (fun C => separation T C P) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero : Tendsto (fun C : ℝ => C⁻¹) atTop (𝓝 0)).pow 10
  have hh := h.const_mul (exp T * (P⁻¹) ^ 10)
  simpa [separation, inv_pow, mul_inv_rev, mul_pow, zero_pow,
    mul_zero, mul_assoc, mul_left_comm] using hh

theorem separation_eventually_before T {P} (hP : 0 < P) clock :
    ∀ᶠ C in atTop, separation T C P < exp clock :=
  (separation_tendsto T hP.ne').eventually (gt_mem_nhds (exp_pos clock))

/-! ## Actual restoration on reset-clock times `-8` to `-7` -/

noncomputable def restore (Gi : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - OutgoingSchedule.sigma (p.1 + 8)) * Gi p.2 +
    OutgoingSchedule.sigma (p.1 + 8) * (4 * p.2)

theorem restore_contDiff {Gi} (hGi : ContDiff ℝ ∞ Gi) :
    ContDiff ℝ ∞ (restore Gi) :=
  ((contDiff_const.sub (OutgoingSchedule.sigma_contDiff.comp (contDiff_fst.add contDiff_const))).mul
    (hGi.comp contDiff_snd)).add
      ((OutgoingSchedule.sigma_contDiff.comp (contDiff_fst.add contDiff_const)).mul
        (contDiff_const.mul contDiff_snd))

theorem restore_error_jet Gi (hGi : ContDiff ℝ ∞ Gi) z eta n :
    iteratedDeriv n (fun e => restore Gi (z, e) - 4 * e) eta =
      (1 - OutgoingSchedule.sigma (z + 8)) * iteratedDeriv n (fun e => Gi e - 4 * e) eta := by
  have he : (fun e => restore Gi (z, e) - 4 * e) =
      fun e => (1 - OutgoingSchedule.sigma (z + 8)) * (Gi e - 4 * e) :=
    funext ((fun Gi (z eta : ℝ) ↦ show restore Gi (z, eta) - 4 * eta =
        (1 - OutgoingSchedule.sigma (z + 8)) * (Gi eta - 4 * eta) by
        dsimp [restore]
        ring) Gi z)
  rw [he]
  exact iteratedDeriv_const_mul _ ((hGi.sub (contDiff_const.mul contDiff_id)).of_le
    (WithTop.coe_le_coe.2 (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt

theorem restore_error_jet_le Gi (hGi : ContDiff ℝ ∞ Gi) z eta n :
    |iteratedDeriv n (fun e => restore Gi (z, e) - 4 * e) eta| ≤
      |iteratedDeriv n (fun e => Gi e - 4 * e) eta| := by
  rw [restore_error_jet Gi hGi, abs_mul,
    abs_of_nonneg (sub_nonneg.2 (OutgoingSchedule.sigma_le_one _))]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (by linarith [OutgoingSchedule.sigma_nonneg (z + 8)])

/-! ## A smooth physical-radius implementation, including the old axis piece -/

/-- The harmless zero extension avoids evaluating the logarithmic clock at the
axis. On every positive radius this is exactly the cutoff in (19). -/
noncomputable def radialSwitch (Xi T X : ℝ) : ℝ :=
  if X ≤ Xi / 2 then 0 else OutgoingSchedule.sigma (log (X / Xi) / T)

theorem radialSwitch_zero {Xi T X} (hXi : 0 < Xi) (hT : 0 < T) (hX : X ≤ Xi) :
    radialSwitch Xi T X = 0 := by
  unfold radialSwitch
  split_ifs with h
  · rfl
  · apply OutgoingSchedule.sigma_zero
    apply div_nonpos_of_nonpos_of_nonneg _ hT.le
    apply log_nonpos
    · exact (div_pos (by linarith : 0 < X) hXi).le
    · exact (div_le_one hXi).2 hX

theorem radialSwitch_eq {Xi T X} (hXi : 0 < Xi) (hT : 0 < T) (hX : 0 < X) :
    radialSwitch Xi T X = OutgoingSchedule.sigma (log (X / Xi) / T) := by
  unfold radialSwitch
  split_ifs with h
  · symm
    apply OutgoingSchedule.sigma_zero
    apply div_nonpos_of_nonpos_of_nonneg _ hT.le
    exact log_nonpos (div_pos hX hXi).le ((div_le_one hXi).2 (by linarith))
  · rfl

theorem radialSwitch_contDiff {Xi T} (hXi : 0 < Xi) (hT : 0 < T) :
    ContDiff ℝ ∞ (radialSwitch Xi T) := by
  apply contDiff_iff_contDiffAt.2
  intro X
  by_cases hX : X < Xi
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : ℝ)) X).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact radialSwitch_zero hXi hT hY.le
  · have hA : 0 < X := hXi.trans_le (le_of_not_gt hX)
    have hc : ContDiffAt ℝ ∞ (fun X => OutgoingSchedule.sigma (log (X / Xi) / T)) X :=
      OutgoingSchedule.sigma_contDiff.contDiffAt.comp X
        (((contDiffAt_log.2 (div_pos hA hXi).ne').comp X
          (contDiffAt_id.div_const Xi)).div_const T)
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hA] with Y hY
    exact radialSwitch_eq hXi hT hY

/-- The supplied old normalized field is continued by its held power law past
`Xi`. Multiplication by this explicit smooth factor performs the transition. -/
noncomputable def shapeField (Xi T : ℝ) (li : ℝ → ℝ) (old : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  old p * exp (radialSwitch Xi T p.1 * (logShape p.2 - li p.2))

theorem shapeField_contDiff {Xi T} (hXi : 0 < Xi) (hT : 0 < T)
    {li} {old} (hli : ContDiff ℝ ∞ li)
    (hold : ContDiff ℝ ∞ old) : ContDiff ℝ ∞ (shapeField Xi T li old) :=
  hold.mul (((radialSwitch_contDiff hXi hT).comp contDiff_fst).mul
    ((logShape_contDiff.comp contDiff_snd).sub (hli.comp contDiff_snd))).exp

theorem shapeField_before {Xi T X} (hXi : 0 < Xi) (hT : 0 < T) (hX : X ≤ Xi)
    li old eta :
    shapeField Xi T li old (X, eta) = old (X, eta) := by
  simp [shapeField, radialSwitch_zero hXi hT hX]

theorem shapeField_eq_profile {Xi C T X} (hXi : 0 < Xi) (hC : 0 < C)
    (hT : 0 < T) (hX : 0 < X) li old eta
    (hold : old (X, eta) = C⁻¹ * exp (log (X / Xi) / 10 + li eta) /
      sqrt (2 * X)) :
    shapeField Xi T li old (X, eta) =
      angular C T li (log (X / Xi), eta) / sqrt (2 * X) := by
  rw [shapeField, hold, radialSwitch_eq hXi hT hX, angular_eq_inv_mul hC]
  dsimp [amplitude, blend]
  rw [(by ring : Real.log (X / Xi) / 10 + ((1 - OutgoingSchedule.sigma (Real.log (X / Xi) / T)) * li eta + OutgoingSchedule.sigma (Real.log (X / Xi) / T) * logShape eta) = (Real.log (X / Xi) / 10 + li eta) + OutgoingSchedule.sigma (Real.log (X / Xi) / T) * (logShape eta - li eta))]
  simp [exp_add]
  ring

theorem shapeField_jet_bound {Xi C T X B K} (hXi : 0 < Xi) (hC : 0 < C)
    (hT : 0 < T) (_ : 0 ≤ X) (hXL : X ≤ Xi * exp T)
    {li} {old} (hli : ContDiff ℝ ∞ li) (hB : 1 ≤ B)
    (hK : 0 ≤ K) n eta
    (hAxis : X ≤ Xi → |iteratedDeriv n (fun e => old (X, e)) eta| ≤ K / C)
    (hHold : Xi ≤ X → ∀ e, old (X, e) =
      C⁻¹ * exp (log (X / Xi) / 10 + li e) / sqrt (2 * X))
    (hl : ∀ i ≤ n, |iteratedDeriv i li eta| ≤ B)
    (hf : ∀ i ≤ n, |iteratedDeriv i logShape eta| ≤ B) :
    |iteratedDeriv n (fun e => shapeField Xi T li old (X, e)) eta| ≤
      (K + (n.factorial * exp (T / 10 + B) * B ^ n) / sqrt (2 * Xi)) / C := by
  by_cases hA : X ≤ Xi
  · have he : (fun e => shapeField Xi T li old (X, e)) = fun e => old (X, e) :=
      funext (shapeField_before hXi hT hA li old)
    rw [he]
    refine (hAxis hA).trans ?_
    apply div_le_div_of_nonneg_right _ hC.le
    exact le_add_of_nonneg_right (by positivity)
  · have hD : 0 < X := hXi.trans (lt_of_not_ge hA)
    have hy : log (X / Xi) ≤ T :=
      (log_le_iff_le_exp (div_pos hD hXi)).2
        ((div_le_iff₀ hXi).2 (by linarith))
    have he : (fun e => shapeField Xi T li old (X, e)) =
        fun e => (sqrt (2 * X))⁻¹ * angular C T li (log (X / Xi), e) := by
      funext e
      rw [shapeField_eq_profile hXi hC hT hD li old e (hHold (le_of_not_ge hA) e)]
      ring
    have hE : ContDiff ℝ ∞ (fun e => angular C T li (log (X / Xi), e)) :=
      (angular_contDiff C T hli).comp (contDiff_const.prodMk contDiff_id)
    rw [he, iteratedDeriv_const_mul _ (hE.of_le (WithTop.coe_le_coe.2
      (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt,
      abs_mul, abs_inv, abs_of_nonneg (sqrt_nonneg _)]
    have hb := angular_jet_bound hC hli hB hy n eta hl hf
    have hs : (sqrt (2 * X))⁻¹ ≤ (sqrt (2 * Xi))⁻¹ := by
      apply inv_anti₀ (sqrt_pos.2 (by positivity))
      exact sqrt_le_sqrt (by linarith)
    calc
      _ ≤ (sqrt (2 * Xi))⁻¹ *
          ((n.factorial * exp (T / 10 + B) * B ^ n) / C) :=
        mul_le_mul hs hb (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        have hkC : 0 ≤ K / C := div_nonneg hK hC.le
        convert! le_add_of_nonneg_left hkC using 1 ; ring

/-! ## Actual compact integrals and their parameter jets -/

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

theorem partial_jet_continuous {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) n :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv n (fun e => F (p.1, e)) p.2) := by
  have hd : Continuous (fun p : ℝ × ℝ => iteratedFDeriv ℝ n (fun e => F (p.1, e)) p.2) := by
    apply continuous_iff_continuousAt.2
    intro p
    exact (ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv
      (fun X e => F (X, e)) n p.1 p.2 hF.contDiffAt).continuousAt
  simpa [iteratedDeriv_eq_iteratedFDeriv] using
    hd.eval_const (fun _ => (1 : ℝ))

theorem integral_iteratedDeriv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {r} (hr : 0 ≤ r) n eta :
    iteratedDeriv n (fun e => ∫ x in (0 : ℝ)..r, F (x, e)) eta =
      ∫ x in (0 : ℝ)..r, iteratedDeriv n (fun e => F (x, e)) eta := by
  have hA : ∀ k e, AEStronglyMeasurable
      (fun x => iteratedDeriv k (fun q => F (x, q)) e) (volume.restrict (Ioc (0 : ℝ) r)) := by
    intro k e
    exact ((partial_jet_continuous hF k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  simpa [intervalIntegral.integral_of_le hr] using
    SmoothParameterIntegral.iteratedDeriv_integral (Eventually.of_forall (fun x => hF.comp (contDiff_const.prodMk contDiff_id)) : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) r), ContDiff ℝ ∞ (fun e => F (x, e))) hA (show SmoothParameterIntegral.LocallyDominatedDeriv (fun e x => F (x, e))
      (volume.restrict (Ioc (0 : ℝ) r)) by
        intro k e
        obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).prod
          (isCompact_closedBall e 1)).exists_bound_of_continuousOn (partial_jet_continuous hF k).continuousOn
        refine ⟨1, zero_lt_one, fun _ => B, integrable_const B, ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        intro q hq
        exact hB (x, q) ⟨⟨hx.1.le, hx.2⟩, Metric.ball_subset_closedBall hq⟩) n eta

theorem integral_jet_bound {F} (hF : ContDiff ℝ ∞ F)
    {r B} (hr : 0 ≤ r) n (eta : ℝ)
    (hB : ∀ x ∈ Ioc (0 : ℝ) r, |iteratedDeriv n (fun e => F (x, e)) eta| ≤ B) :
    |iteratedDeriv n (fun e => ∫ x in (0 : ℝ)..r, F (x, e)) eta| ≤ B * r := by
  rw [integral_iteratedDeriv hF hr]
  simpa [norm_eq_abs, sub_zero, abs_of_nonneg hr] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => iteratedDeriv n (fun e => F (x, e)) eta)
      (fun x hx => hB x ((uIoc_of_le hr) ▸ hx))

theorem product_jet_bound {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    n (eta : ℝ) {A B : ℝ} (hA : 0 ≤ A) (_ : 0 ≤ B)
    (hfb : ∀ k ≤ n, |iteratedDeriv k f eta| ≤ A)
    (hgb : ∀ k ≤ n, |iteratedDeriv k g eta| ≤ B) :
    |iteratedDeriv n (fun e => f e * g e) eta| ≤ 2 ^ n * A * B := by
  have h := norm_iteratedFDeriv_mul_le hf hg eta (nat_le_infty n)
  simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_abs] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hfb k hkn) (Nat.cast_nonneg _)
      · exact hgb (n - k) (Nat.sub_le _ _)
      · exact abs_nonneg _
      · positivity
    _ = 2 ^ n * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl

/-! ## The five actual scaled history rows -/

noncomputable def scaledE (R : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sqrt (2 * R * p.1) * f p

noncomputable def rowM (u : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, u (x, eta)

noncomputable def rowI (R : ℝ) (f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, sqrt (2 * x) * scaledE R f (x, eta)

noncomputable def rowJ (R : ℝ) (u f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, u (x, eta) * sqrt (2 * x) * scaledE R f (x, eta)

noncomputable def rowS (R : ℝ) (u f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, u (x, eta) ^ 2 - scaledE R f (x, eta) ^ 2 / 2

noncomputable def rowP (R : ℝ) (f : ℝ × ℝ → ℝ) (r eta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, scaledE R f (x, eta) ^ 2 / (2 * x)

theorem sqrt_scaled_product {R x} (hR : 0 ≤ R) (hx : 0 ≤ x) :
    sqrt (2 * x) * sqrt (2 * R * x) = 2 * sqrt R * x := by grind [sqrt_mul hR, sqrt_mul, sq_sqrt, sqrt_nonneg]

theorem scaledE_sq {R x} (hR : 0 ≤ R) (hx : 0 ≤ x)
    f eta :
    scaledE R f (x, eta) ^ 2 = 2 * R * x * f (x, eta) ^ 2 := by simp_all [scaledE, mul_pow, sq_sqrt]

theorem rowI_normalized {R r} (hR : 0 ≤ R) (hr : 0 ≤ r)
    f eta :
    rowI R f r eta = ∫ x in (0 : ℝ)..r, (2 * sqrt R * x) * f (x, eta) := by
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp [scaledE]
  rw [← mul_assoc, sqrt_scaled_product hR (((uIcc_of_le hr) ▸ hx).1 : 0 ≤ x)]

theorem rowJ_normalized {R r} (hR : 0 ≤ R) (hr : 0 ≤ r)
    u f eta :
    rowJ R u f r eta =
      ∫ x in (0 : ℝ)..r, (2 * sqrt R * x) * (u (x, eta) * f (x, eta)) := by
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp [scaledE]
  calc
    _ = (sqrt (2 * x) * sqrt (2 * R * x)) * (u (x, eta) * f (x, eta)) := by ring
    _ = _ := by rw [sqrt_scaled_product hR (((uIcc_of_le hr) ▸ hx).1 : 0 ≤ x)]

theorem rowS_normalized {R r} (hR : 0 ≤ R) (hr : 0 ≤ r)
    u f eta :
    rowS R u f r eta =
      ∫ x in (0 : ℝ)..r, u (x, eta) ^ 2 - (R * x) * f (x, eta) ^ 2 := by
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp
  rw [scaledE_sq hR (((uIcc_of_le hr) ▸ hx).1 : 0 ≤ x)]
  ring

theorem rowP_normalized {R r} (hR : 0 ≤ R) (hr : 0 ≤ r)
    f eta :
    rowP R f r eta = ∫ x in (0 : ℝ)..r, R * f (x, eta) ^ 2 := by
  unfold rowP
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
  rw [scaledE_sq hR hx'.1.le]
  field_simp [hx'.1.ne']


/-- All five finite-jet estimates are estimates of the actual row integrals.
Only the parameter jets of the two input fields are bounded in the hypotheses. -/
theorem rows_jet_bounds {R r B K C} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 < C)
    {u f} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    n eta
    (hub : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e => u (x, e)) eta| ≤ B)
    (hfb : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e => f (x, e)) eta| ≤ K / C) :
    |iteratedDeriv n (rowM u r) eta| ≤ B * r ∧
    |iteratedDeriv n (rowI R f r) eta| ≤ 2 * sqrt R * (K / C) * r ^ 2 ∧
    |iteratedDeriv n (rowJ R u f r) eta| ≤ 2 * sqrt R * (2 ^ n * B * (K / C)) * r ^ 2 ∧
    |iteratedDeriv n (rowS R u f r) eta| ≤
      (2 ^ n * B ^ 2 + R * r * (2 ^ n * (K / C) ^ 2)) * r ∧
    |iteratedDeriv n (rowP R f r) eta| ≤ R * (2 ^ n * (K / C) ^ 2) * r := by
  have hKC : 0 ≤ K / C := div_nonneg hK hC.le
  have hus (x : ℝ) : ContDiff ℝ ∞ (fun e => u (x, e)) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hfs (x : ℝ) : ContDiff ℝ ∞ (fun e => f (x, e)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have huf (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) r) :
      |iteratedDeriv n (fun e => u (x, e) * f (x, e)) eta| ≤ 2 ^ n * B * (K / C) :=
    product_jet_bound (hus x) (hfs x) n eta hB hKC (hub x hx) (hfb x hx)
  have huu (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) r) :
      |iteratedDeriv n (fun e => u (x, e) ^ 2) eta| ≤ 2 ^ n * B ^ 2 := by
    simpa [pow_two, mul_assoc] using
      product_jet_bound (hus x) (hus x) n eta hB hB (hub x hx) (hub x hx)
  have hff (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) r) :
      |iteratedDeriv n (fun e => f (x, e) ^ 2) eta| ≤ 2 ^ n * (K / C) ^ 2 := by
    simpa [pow_two, mul_assoc] using
      product_jet_bound (hfs x) (hfs x) n eta hKC hKC (hfb x hx) (hfb x hx)
  have hM := integral_jet_bound hu hr n eta (fun x hx => hub x hx n le_rfl)
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · have he : rowI R f r = fun e => ∫ x in (0 : ℝ)..r, (2 * sqrt R * x) * f (x, e) :=
      funext (rowI_normalized hR hr f)
    rw [he]
    have hi := integral_jet_bound
      (F := fun p => (2 * sqrt R * p.1) * f p)
      (((contDiff_const.mul contDiff_const).mul contDiff_fst).mul hf) hr n eta
      (B := (2 * sqrt R * r) * (K / C)) ?_
    · convert! hi using 1 ; ring
    · intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      dsimp
      rw [iteratedDeriv_const_mul _ ((hfs x).of_le (nat_le_infty n)).contDiffAt,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt R * x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by positivity))
        (hfb x hx n le_rfl) (abs_nonneg _) (by positivity)
  · have he : rowJ R u f r = fun e => ∫ x in (0 : ℝ)..r,
        (2 * sqrt R * x) * (u (x, e) * f (x, e)) :=
      funext (rowJ_normalized hR hr u f)
    rw [he]
    have hi := integral_jet_bound
      (F := fun p => (2 * sqrt R * p.1) * (u p * f p))
      (((contDiff_const.mul contDiff_const).mul contDiff_fst).mul (hu.mul hf)) hr n eta
      (B := (2 * sqrt R * r) * (2 ^ n * B * (K / C))) ?_
    · convert! hi using 1 ; ring
    · intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      dsimp
      rw [iteratedDeriv_const_mul _ (((hus x).mul (hfs x)).of_le (nat_le_infty n)).contDiffAt,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt R * x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by positivity))
        (huf x hx) (abs_nonneg _) (by positivity)
  · have he : rowS R u f r = fun e => ∫ x in (0 : ℝ)..r,
        u (x, e) ^ 2 - (R * x) * f (x, e) ^ 2 := funext (rowS_normalized hR hr u f)
    rw [he]
    apply integral_jet_bound ((hu.pow 2).sub ((contDiff_const.mul contDiff_fst).mul (hf.pow 2))) hr n eta
    intro x hx
    have hA := iteratedDeriv_sub (x := eta) (((hus x).pow 2).of_le (nat_le_infty n)).contDiffAt
      (((contDiff_const : ContDiff ℝ ∞ (fun _ => R * x)).mul
        ((hfs x).pow 2)).of_le (nat_le_infty n)).contDiffAt
    change |iteratedDeriv n ((fun e => u (x, e) ^ 2) - (fun e => (R * x) * f (x, e) ^ 2)) eta| ≤ _
    rw [hA, iteratedDeriv_const_mul _ (((hfs x).pow 2).of_le (nat_le_infty n)).contDiffAt]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (mul_nonneg hR hx.1.le)]
    exact add_le_add (huu x hx) (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hR)
      (hff x hx) (abs_nonneg _) (mul_nonneg hR hr))
  · have he : rowP R f r = fun e => ∫ x in (0 : ℝ)..r, R * f (x, e) ^ 2 :=
      funext (rowP_normalized hR hr f)
    rw [he]
    apply integral_jet_bound (contDiff_const.mul (hf.pow 2)) hr n eta
    intro x hx
    rw [iteratedDeriv_const_mul _ (((hfs x).pow 2).of_le (nat_le_infty n)).contDiffAt,
      abs_mul, abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (hff x hx) hR

/-! The following coefficient contains only fixed upstream data. -/

noncomputable def prefixCoefficient (n : ℕ) (B K L : ℝ) : ℝ :=
  B + 2 * (L + 1) * K + 2 * (L + 1) * (2 ^ n * B * K) + 2 ^ n * (B ^ 2 + L * K ^ 2)

noncomputable def prefixJetSize (n : ℕ) (R r : ℝ) (u f : ℝ × ℝ → ℝ) (eta : ℝ) : ℝ :=
  |iteratedDeriv n (rowM u r) eta| + |iteratedDeriv n (rowI R f r) eta| +
    |iteratedDeriv n (rowJ R u f r) eta| + |iteratedDeriv n (rowS R u f r) eta| +
    |iteratedDeriv n (rowP R f r) eta|

theorem prefixJetSize_bound {R r L B K C} (hR : 0 ≤ R) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hRL : R * r = L) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 1 ≤ C)
    {u f} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    n eta
    (hub : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e => u (x, e)) eta| ≤ B)
    (hfb : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e => f (x, e)) eta| ≤ K / C) :
    prefixJetSize n R r u f eta ≤
      prefixCoefficient n B K L * r + (2 ^ n * L * K ^ 2) / C ^ 2 := by
  have hA : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hL : 0 ≤ L := hRL ▸ mul_nonneg hR hr
  have hKC : 0 ≤ K / C := div_nonneg hK hA.le
  have hD : K / C ≤ K := div_le_self hK hC
  have hrr : sqrt R * r ≤ L + 1 := calc
    _ ≤ (R + 1) * r := mul_le_mul_of_nonneg_right (by linarith [sqrt_nonneg R, sq_sqrt hR, sq_nonneg (sqrt R - 1)] : Real.sqrt R ≤ R + 1) hr
    _ = L + r := by rw [add_mul, hRL, one_mul]
    _ ≤ L + 1 := add_le_add_right hr1 L
  obtain ⟨hM, hI, hJ, hS, hP⟩ := rows_jet_bounds hR hr hB hK hA hu hf n eta hub hfb
  have hI' : |iteratedDeriv n (rowI R f r) eta| ≤ (2 * (L + 1) * K) * r := by
    apply hI.trans
    calc
      _ = (2 * (sqrt R * r) * (K / C)) * r := by ring
      _ ≤ _ := by gcongr
  have hJ' : |iteratedDeriv n (rowJ R u f r) eta| ≤
      (2 * (L + 1) * (2 ^ n * B * K)) * r := by
    apply hJ.trans
    calc
      _ = (2 * (sqrt R * r) * (2 ^ n * B * (K / C))) * r := by ring
      _ ≤ _ := by gcongr
  have hS' : |iteratedDeriv n (rowS R u f r) eta| ≤
      (2 ^ n * (B ^ 2 + L * K ^ 2)) * r := by
    apply hS.trans
    rw [hRL]
    calc
      _ ≤ (2 ^ n * B ^ 2 + L * (2 ^ n * K ^ 2)) * r := by gcongr
      _ = _ := by ring
  have hP' : |iteratedDeriv n (rowP R f r) eta| ≤ (2 ^ n * L * K ^ 2) / C ^ 2 := by
    apply hP.trans_eq
    rw [← hRL, div_pow]
    ring
  dsimp [prefixJetSize, prefixCoefficient]
  linarith

/-! ## The ideal prefix has small rows too -/

noncomputable def idealWeightI (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, sqrt (2 * x) * x ^ (1 / 10 : ℝ)

noncomputable def idealWeightS (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, x ^ (1 / 5 : ℝ) / 2

noncomputable def idealWeightP (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, x ^ (1 / 5 : ℝ) / (2 * x)

theorem idealWeightI_bound {r} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    |idealWeightI r| ≤ 2 * r := by
  simpa [idealWeightI, norm_eq_abs, sub_zero, abs_of_nonneg hr] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => sqrt (2 * x) * x ^ (1 / 10 : ℝ)) (C := 2) (a := 0) (b := r) (by
        intro x hx
        have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
        have hx0 : 0 ≤ x := hx'.1.le
        have hx1 : x ≤ 1 := hx'.2.trans hr1
        have hs : sqrt (2 * x) ≤ 2 := by
          nlinarith [sq_sqrt (show 0 ≤ 2 * x by positivity), sqrt_nonneg (2 * x)]
        rw [norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _),
          abs_of_nonneg (rpow_nonneg hx0 _)]
        exact (mul_le_mul hs (rpow_le_one hx0 hx1 (by norm_num))
          (rpow_nonneg hx0 _) (by norm_num)).trans_eq (by ring)))

theorem idealWeightS_bound {r} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    |idealWeightS r| ≤ r / 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => x ^ (1 / 5 : ℝ) / 2) (C := 1 / 2) (a := 0) (b := r) (by
      intro x hx
      have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
      have hx0 : 0 ≤ x := hx'.1.le
      rw [norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (rpow_le_one hx'.1.le (hx'.2.trans hr1) (by norm_num)) (by norm_num))
  calc
    |idealWeightS r| ≤ (1 / 2) * |r - 0| := h
    _ = r / 2 := by rw [sub_zero, abs_of_nonneg hr]; ring

theorem idealWeightP_eq {r} (hr : 0 ≤ r) :
    idealWeightP r = (5 / 2) * r ^ (1 / 5 : ℝ) := by
  calc
    _ = ∫ x in (0 : ℝ)..r, (1 / 2 : ℝ) * x ^ (-4 / 5 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      have hx' : x ∈ Ioc (0 : ℝ) r := (uIoc_of_le hr) ▸ hx
      rw [show (-4 / 5 : ℝ) = (1 / 5 : ℝ) - 1 by norm_num,
        rpow_sub hx'.1, rpow_one]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -4 / 5))]
      norm_num
      ring

noncomputable def idealM (G : ℝ → ℝ) (r eta : ℝ) : ℝ := r * G eta

noncomputable def idealI (A : ℝ → ℝ) (r eta : ℝ) : ℝ := idealWeightI r * A eta

noncomputable def idealJ (G A : ℝ → ℝ) (r eta : ℝ) : ℝ := idealWeightI r * (G eta * A eta)

noncomputable def idealS (G A : ℝ → ℝ) (r eta : ℝ) : ℝ :=
  r * G eta ^ 2 - idealWeightS r * A eta ^ 2

noncomputable def idealP (A : ℝ → ℝ) (r eta : ℝ) : ℝ := idealWeightP r * A eta ^ 2

theorem ideal_power_square {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 10 : ℝ)) ^ 2 = x ^ (1 / 5 : ℝ) := by
  rw [← rpow_mul_natCast hx]
  norm_num

theorem ideal_rows_are_integrals {r} (hr : 0 ≤ r) G A eta :
    idealM G r eta = (∫ _x in (0 : ℝ)..r, G eta) ∧
    idealI A r eta = (∫ x in (0 : ℝ)..r, sqrt (2 * x) * (A eta * x ^ (1 / 10 : ℝ))) ∧
    idealJ G A r eta = (∫ x in (0 : ℝ)..r, G eta * sqrt (2 * x) *
      (A eta * x ^ (1 / 10 : ℝ))) ∧
    idealS G A r eta = (∫ x in (0 : ℝ)..r, G eta ^ 2 - (A eta * x ^ (1 / 10 : ℝ)) ^ 2 / 2) ∧
    idealP A r eta = (∫ x in (0 : ℝ)..r, (A eta * x ^ (1 / 10 : ℝ)) ^ 2 / (2 * x)) := by
  refine ⟨by simp [idealM], ?_, ?_, ?_, ?_⟩
  · grind [idealI, idealWeightI, ← intervalIntegral.integral_mul_const, intervalIntegral.integral_congr]
  · rw [idealJ, idealWeightI, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · have hA : IntervalIntegrable (fun x => x ^ (1 / 5 : ℝ) / 2 * A eta ^ 2) volume 0 r :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 5)).div_const 2).mul_const _
    have he : (∫ x in (0 : ℝ)..r, G eta ^ 2 - (A eta * x ^ (1 / 10 : ℝ)) ^ 2 / 2) =
        ∫ x in (0 : ℝ)..r, G eta ^ 2 - (x ^ (1 / 5 : ℝ) / 2) * A eta ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 : 0 ≤ x := ((uIcc_of_le hr) ▸ hx).1
      dsimp
      rw [mul_pow, ideal_power_square hx0]
      ring
    rw [he, intervalIntegral.integral_sub intervalIntegrable_const hA,
      intervalIntegral.integral_mul_const]
    simp [idealS, idealWeightS]
  · rw [idealP, idealWeightP, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := ((uIcc_of_le hr) ▸ hx).1
    dsimp
    rw [mul_pow, ideal_power_square hx0]
    ring

noncomputable def idealPrefixJetSize (n : ℕ) (r : ℝ) (G A : ℝ → ℝ) (eta : ℝ) : ℝ :=
  |iteratedDeriv n (idealM G r) eta| + |iteratedDeriv n (idealI A r) eta| +
    |iteratedDeriv n (idealJ G A r) eta| + |iteratedDeriv n (idealS G A r) eta| +
    |iteratedDeriv n (idealP A r) eta|

noncomputable def idealPrefixCoefficient (n : ℕ) (B K : ℝ) : ℝ :=
  B + 2 * K + 2 * (2 ^ n * B * K) + 2 ^ n * B ^ 2 + (2 ^ n * K ^ 2) / 2

theorem idealPrefixJetSize_bound {r B K} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) {G A} (hG : ContDiff ℝ ∞ G)
    (hA : ContDiff ℝ ∞ A) n eta
    (hGb : ∀ k ≤ n, |iteratedDeriv k G eta| ≤ B)
    (hAb : ∀ k ≤ n, |iteratedDeriv k A eta| ≤ K) :
    idealPrefixJetSize n r G A eta ≤ idealPrefixCoefficient n B K * r +
      (5 / 2) * (2 ^ n * K ^ 2) * r ^ (1 / 5 : ℝ) := by
  have hAA : |iteratedDeriv n (A · ^ 2) eta| ≤ 2 ^ n * K ^ 2 := by
    simpa [pow_two, mul_assoc] using product_jet_bound hA hA n eta hK hK hAb hAb
  have hGA := product_jet_bound hG hA n eta hB hK hGb hAb
  have hm : |iteratedDeriv n (idealM G r) eta| ≤ B * r := by
    change |iteratedDeriv n (r * G ·) eta| ≤ _
    rw [iteratedDeriv_const_mul _ (hG.of_le (nat_le_infty n)).contDiffAt,
      abs_mul, abs_of_nonneg hr]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hGb n le_rfl) hr
  have hi : |iteratedDeriv n (idealI A r) eta| ≤ 2 * K * r := by
    change |iteratedDeriv n (idealWeightI r * A ·) eta| ≤ _
    rw [iteratedDeriv_const_mul _ (hA.of_le (nat_le_infty n)).contDiffAt, abs_mul]
    convert! mul_le_mul (idealWeightI_bound hr hr1) (hAb n le_rfl)
      (abs_nonneg _) (by positivity) using 1 ; ring
  have hj : |iteratedDeriv n (idealJ G A r) eta| ≤ 2 * (2 ^ n * B * K) * r := by
    change |iteratedDeriv n (fun e => idealWeightI r * (G e * A e)) eta| ≤ _
    rw [iteratedDeriv_const_mul _ ((hG.mul hA).of_le (nat_le_infty n)).contDiffAt, abs_mul]
    convert! mul_le_mul (idealWeightI_bound hr hr1) hGA (abs_nonneg _) (by positivity) using 1 ; ring
  have hs : |iteratedDeriv n (idealS G A r) eta| ≤
      (2 ^ n * B ^ 2 + (2 ^ n * K ^ 2) / 2) * r := by
    change |iteratedDeriv n ((r * G · ^ 2) - (idealWeightS r * A · ^ 2)) eta| ≤ _
    rw [iteratedDeriv_sub ((contDiff_const.mul (hG.pow 2)).of_le (nat_le_infty n)).contDiffAt
      ((contDiff_const.mul (hA.pow 2)).of_le (nat_le_infty n)).contDiffAt,
      iteratedDeriv_const_mul _ ((hG.pow 2).of_le (nat_le_infty n)).contDiffAt,
      iteratedDeriv_const_mul _ ((hA.pow 2).of_le (nat_le_infty n)).contDiffAt]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    have hD := mul_le_mul_of_nonneg_left (by simpa [pow_two, mul_assoc] using product_jet_bound hG hG n eta hB hB hGb hGb : |iteratedDeriv n (G · ^ 2) eta| ≤ 2 ^ n * B ^ 2) hr
    have hC := mul_le_mul (idealWeightS_bound hr hr1) hAA (abs_nonneg _) (by positivity)
    linarith
  have hp : |iteratedDeriv n (idealP A r) eta| ≤
      (5 / 2) * (2 ^ n * K ^ 2) * r ^ (1 / 5 : ℝ) := by
    change |iteratedDeriv n (idealWeightP r * A · ^ 2) eta| ≤ _
    rw [iteratedDeriv_const_mul _ ((hA.pow 2).of_le (nat_le_infty n)).contDiffAt,
      abs_mul, idealWeightP_eq hr, abs_of_nonneg (by positivity)]
    convert! mul_le_mul_of_nonneg_left hAA
      (show 0 ≤ (5 / 2 : ℝ) * r ^ (1 / 5 : ℝ) by positivity) using 1 ; ring
  dsimp [idealPrefixJetSize, idealPrefixCoefficient]
  linarith

theorem separation_fifth_tendsto T {P} (hP : P ≠ 0) :
    Tendsto (fun C => separation T C P ^ (1 / 5 : ℝ)) atTop (𝓝 0) := by
  have h := (continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).tendsto 0
  simpa [comp_def] using h.comp (separation_tendsto T hP)

/-! ## Genuine restoration debts on a positive compact interval -/

theorem smooth_parameter_interval {a b} (hab : a ≤ b) {F : ℝ × ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ e, ContDiffAt ℝ ∞ F (x, e)) :
    ContDiff ℝ ∞ (fun e => ∫ x in a..b, F (x, e)) ∧
    ∀ n e, iteratedDeriv n (fun q => ∫ x in a..b, F (x, q)) e =
      ∫ x in a..b, iteratedDeriv n (fun q => F (x, q)) e := by
  have hj (k : ℕ) : ContinuousOn
      (fun p => iteratedDeriv k (fun e => F (p.1, e)) p.2) (Icc a b ×ˢ univ) := by
    rintro ⟨x, e⟩ hx
    have hc := (ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv
      (fun x e => F (x, e)) k x e (hF x hx.1 e)).continuousAt.eval_const
        (fun _ => (1 : ℝ))
    simpa [iteratedDeriv_eq_iteratedFDeriv] using hc.continuousWithinAt
  have hs : ∀ᵐ x ∂volume.restrict (Ioc a b), ContDiff ℝ ∞ (fun e => F (x, e)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply contDiff_iff_contDiffAt.2
    intro e
    exact (hF x ⟨hx.1.le, hx.2⟩ e).comp e (contDiffAt_const.prodMk contDiffAt_id)
  have hm : ∀ k e, AEStronglyMeasurable
      (fun x => iteratedDeriv k (fun q => F (x, q)) e) (volume.restrict (Ioc a b)) := by
    intro k e
    have hc : ContinuousOn (fun x => iteratedDeriv k (fun q => F (x, q)) e) (Icc a b) := by apply ((hj k).comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, mem_univ _⟩))
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd : SmoothParameterIntegral.LocallyDominatedDeriv (fun e x => F (x, e))
      (volume.restrict (Ioc a b)) := by
    intro k e
    have hc := (hj k).mono (Set.prod_mono (Subset.refl _) (subset_univ (Metric.closedBall e 1)))
    obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Icc a b)).prod
      (isCompact_closedBall e 1)).exists_bound_of_continuousOn hc
    refine ⟨1, zero_lt_one, fun _ => B, integrable_const B, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro q hq
    exact hB (x, q) ⟨⟨hx.1.le, hx.2⟩, Metric.ball_subset_closedBall hq⟩
  constructor
  · simpa [intervalIntegral.integral_of_le hab] using
          SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv hs hm hd
  · intro n e
    simpa [intervalIntegral.integral_of_le hab] using
      SmoothParameterIntegral.iteratedDeriv_integral hs hm hd n e

theorem integral_jet_bound_on {a b B} (hab : a ≤ b) {F}
    (hF : ∀ x ∈ Icc a b, ∀ e, ContDiffAt ℝ ∞ F (x, e)) n (eta : ℝ)
    (hB : ∀ x ∈ Ioc a b, |iteratedDeriv n (fun e => F (x, e)) eta| ≤ B) :
    |iteratedDeriv n (fun e => ∫ x in a..b, F (x, e)) eta| ≤ B * (b - a) := by
  rw [(smooth_parameter_interval hab hF).2 n eta]
  simpa [norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => iteratedDeriv n (fun e => F (x, e)) eta)
      (fun x hx => hB x ((uIoc_of_le hab) ▸ hx))

noncomputable def restoreDefect (Gi : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  restore Gi (log p.1, p.2) - 4 * p.2

noncomputable def restoreDensityJ (Gi A : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (sqrt (2 * p.1) * p.1 ^ (1 / 10 : ℝ)) * (restoreDefect Gi p * A p.2)

noncomputable def restoreDensityS (Gi : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  restoreDefect Gi p * (restore Gi (log p.1, p.2) + 4 * p.2)

theorem restore_local_smooth {Gi A} (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A)
    {x} (hx : 0 < x) eta :
    ContDiffAt ℝ ∞ (restoreDefect Gi) (x, eta) ∧
    ContDiffAt ℝ ∞ (restoreDensityJ Gi A) (x, eta) ∧
    ContDiffAt ℝ ∞ (restoreDensityS Gi) (x, eta) := by
  have hr : ContDiffAt ℝ ∞ (fun p => restore Gi (log p.1, p.2)) (x, eta) :=
    (restore_contDiff hGi).contDiffAt.comp (x, eta)
      (((contDiffAt_log.2 hx.ne').comp (x, eta) contDiffAt_fst).prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (fun p => 4 * p.2) (x, eta) :=
    contDiffAt_const.mul contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (restoreDefect Gi) (x, eta) := hr.sub hg
  refine ⟨hd, ?_, hd.mul (hr.add hg)⟩
  exact (((contDiffAt_const.mul contDiffAt_fst).sqrt (by positivity : (2 : ℝ) * x ≠ 0)).mul
    (contDiffAt_fst.rpow_const_of_ne hx.ne')).mul (hd.mul (hA.contDiffAt.comp (x, eta) contDiffAt_snd))

noncomputable def restoreDebtM (Gi : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  ∫ x in a..b, restoreDefect Gi (x, eta)

noncomputable def restoreDebtJ (Gi A : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  ∫ x in a..b, restoreDensityJ Gi A (x, eta)

noncomputable def restoreDebtS (Gi : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  ∫ x in a..b, restoreDensityS Gi (x, eta)

noncomputable def restoreJetSize (n : ℕ) (Gi A : ℝ → ℝ) (a b eta : ℝ) : ℝ :=
  |iteratedDeriv n (restoreDebtM Gi a b) eta| +
    |iteratedDeriv n (restoreDebtJ Gi A a b) eta| +
    |iteratedDeriv n (restoreDebtS Gi a b) eta|

/-- The angular field is unchanged during restoration; its two pure-angular
rows have zero restoration debt. These are the other three actual row debts. -/
theorem restoreJetSize_bound {a b B K delta} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hd : 0 ≤ delta)
    {Gi A} (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A)
    n eta
    (hgb : ∀ k ≤ n, |iteratedDeriv k (fun e => 4 * e) eta| ≤ B)
    (habound : ∀ k ≤ n, |iteratedDeriv k A eta| ≤ K)
    (hdef : ∀ k ≤ n, |iteratedDeriv k (fun e => Gi e - 4 * e) eta| ≤ delta) :
    restoreJetSize n Gi A a b eta ≤
      delta * (1 + 2 * (2 ^ n * K) + 2 ^ n * (delta + 2 * B)) := by
  have hG : 0 ≤ b - a := sub_nonneg.2 hab
  have hE : b - a ≤ 1 := by linarith
  have hD (x : ℝ) : ContDiff ℝ ∞ (fun e => restore Gi (log x, e)) :=
    (restore_contDiff hGi).comp (contDiff_const.prodMk contDiff_id)
  have hC (x : ℝ) : ContDiff ℝ ∞ (fun e => restoreDefect Gi (x, e)) :=
    (hD x).sub (contDiff_const.mul contDiff_id)
  have hdb (x : ℝ) (k : ℕ) (hk : k ≤ n) :
      |iteratedDeriv k (fun e => restoreDefect Gi (x, e)) eta| ≤ delta :=
    (restore_error_jet_le Gi hGi (log x) eta k).trans (hdef k hk)
  have hF (x : ℝ) : ContDiff ℝ ∞ (fun e => restore Gi (log x, e) + 4 * e) :=
    (hD x).add (contDiff_const.mul contDiff_id)
  have hm : |iteratedDeriv n (restoreDebtM Gi a b) eta| ≤ delta * (b - a) :=
    integral_jet_bound_on hab (fun x hx e => (restore_local_smooth hGi hA (ha.trans_le hx.1) e).1)
      n eta (fun x hx => hdb x n le_rfl)
  have hs : |iteratedDeriv n (restoreDebtS Gi a b) eta| ≤
      (2 ^ n * delta * (delta + 2 * B)) * (b - a) := by
    apply integral_jet_bound_on hab (fun x hx e => (restore_local_smooth hGi hA (ha.trans_le hx.1) e).2.2)
      n eta
    intro x hx
    exact product_jet_bound (hC x) (hF x) n eta hd (by positivity) (hdb x) ((fun x k hk ↦ show |iteratedDeriv k (fun e => restore Gi (log x, e) + 4 * e) eta| ≤ delta + 2 * B by
        have he : (fun e => restore Gi (log x, e) + 4 * e) =
            (fun e => restoreDefect Gi (x, e)) + (fun e => 2 * (4 * e)) := by
          funext e
          dsimp [restoreDefect]
          ring
        have hg4 : ContDiff ℝ ∞ (fun e : ℝ => 4 * e) := contDiff_const.mul contDiff_id
        have hg8 : ContDiff ℝ ∞ (fun e : ℝ => 2 * (4 * e)) := contDiff_const.mul hg4
        rw [he, iteratedDeriv_add ((hC x).of_le (nat_le_infty k)).contDiffAt
          (hg8.of_le (nat_le_infty k)).contDiffAt,
          iteratedDeriv_const_mul _ (hg4.of_le (nat_le_infty k)).contDiffAt]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (hdb x k hk) (mul_le_mul_of_nonneg_left (hgb k hk) (by norm_num))) x)
  have hm' := hm.trans (mul_le_of_le_one_right hd hE)
  have hj' := (show |iteratedDeriv n (restoreDebtJ Gi A a b) eta| ≤
      (2 * (2 ^ n * delta * K)) * (b - a) by
      apply integral_jet_bound_on hab (fun x hx e => (restore_local_smooth hGi hA (ha.trans_le hx.1) e).2.1)
        n eta
      intro x hx
      have hx0 : 0 ≤ x := (ha.trans hx.1).le
      have hx1 : x ≤ 1 := hx.2.trans hb
      change |iteratedDeriv n (fun e => (sqrt (2 * x) * x ^ (1 / 10 : ℝ)) *
        (restoreDefect Gi (x, e) * A e)) eta| ≤ _
      rw [iteratedDeriv_const_mul _ (((hC x).mul hA).of_le (nat_le_infty n)).contDiffAt, abs_mul]
      exact mul_le_mul (show |sqrt (2 * x) * x ^ (1 / 10 : ℝ)| ≤ 2 by
          rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (rpow_nonneg hx0 _)]
          have hs : sqrt (2 * x) ≤ 2 := by
            nlinarith [sq_sqrt (show 0 ≤ 2 * x by positivity), sqrt_nonneg (2 * x)]
          exact (mul_le_mul hs (rpow_le_one hx0 hx1 (by norm_num))
            (rpow_nonneg hx0 _) (by norm_num)).trans_eq (by ring)) (product_jet_bound (hC x) hA n eta hd hK (hdb x) habound)
        (abs_nonneg _) (by norm_num)).trans (mul_le_of_le_one_right (by positivity) hE)
  have hs' := hs.trans (mul_le_of_le_one_right (by positivity) hE)
  dsimp [restoreJetSize]
  linarith

/-! ## Subtracting the ideal rows and including restoration -/

theorem rows_contDiff {R r} (hR : 0 ≤ R) (hr : 0 ≤ r) {u f}
    (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rowM u r) ∧ ContDiff ℝ ∞ (rowI R f r) ∧
    ContDiff ℝ ∞ (rowJ R u f r) ∧ ContDiff ℝ ∞ (rowS R u f r) ∧
    ContDiff ℝ ∞ (rowP R f r) := by
  refine ⟨(smooth_parameter_interval hr (fun _ _ _ => hu.contDiffAt)).1, ?_, ?_, ?_, ?_⟩
  · have he := funext (rowI_normalized hR hr f)
    rw [he]
    exact (smooth_parameter_interval hr (fun _ _ _ =>
      (((contDiff_const.mul contDiff_fst).mul hf).contDiffAt))).1
  · have he := funext (rowJ_normalized hR hr u f)
    rw [he]
    exact (smooth_parameter_interval hr (fun _ _ _ =>
      (((contDiff_const.mul contDiff_fst).mul (hu.mul hf)).contDiffAt))).1
  · have he := funext (rowS_normalized hR hr u f)
    rw [he]
    exact (smooth_parameter_interval hr (fun _ _ _ =>
      ((hu.pow 2).sub ((contDiff_const.mul contDiff_fst).mul (hf.pow 2))).contDiffAt)).1
  · have he := funext (rowP_normalized hR hr f)
    rw [he]
    exact (smooth_parameter_interval hr (fun _ _ _ =>
      (contDiff_const.mul (hf.pow 2)).contDiffAt)).1

theorem ideal_rows_contDiff r {G A} (hG : ContDiff ℝ ∞ G)
    (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (idealM G r) ∧ ContDiff ℝ ∞ (idealI A r) ∧
    ContDiff ℝ ∞ (idealJ G A r) ∧ ContDiff ℝ ∞ (idealS G A r) ∧
    ContDiff ℝ ∞ (idealP A r) :=
  ⟨contDiff_const.mul hG, contDiff_const.mul hA, contDiff_const.mul (hG.mul hA),
    (contDiff_const.mul (hG.pow 2)).sub (contDiff_const.mul (hA.pow 2)),
    contDiff_const.mul (hA.pow 2)⟩

theorem abs_jet_sub_add_le {F G H : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hH : ContDiff ℝ ∞ H) n eta :
    |iteratedDeriv n (fun e => F e - G e + H e) eta| ≤
      |iteratedDeriv n F eta| + |iteratedDeriv n G eta| + |iteratedDeriv n H eta| := by
  change |iteratedDeriv n ((F - G) + H) eta| ≤ _
  rw [iteratedDeriv_add (f := F - G) (g := H) ((hF.sub hG).of_le (nat_le_infty n)).contDiffAt
    (hH.of_le (nat_le_infty n)).contDiffAt,
    iteratedDeriv_sub (hF.of_le (nat_le_infty n)).contDiffAt (hG.of_le (nat_le_infty n)).contDiffAt]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)

theorem abs_jet_sub_le {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    n eta :
    |iteratedDeriv n (fun e => F e - G e) eta| ≤
      |iteratedDeriv n F eta| + |iteratedDeriv n G eta| := by
  change |iteratedDeriv n (F - G) eta| ≤ _
  rw [iteratedDeriv_sub (hF.of_le (nat_le_infty n)).contDiffAt (hG.of_le (nat_le_infty n)).contDiffAt]
  exact abs_sub _ _

noncomputable def resetDebtM (u : ℝ × ℝ → ℝ) (Gi : ℝ → ℝ) (r b eta : ℝ) : ℝ :=
  rowM u r eta - idealM (4 * ·) r eta + restoreDebtM Gi r b eta

noncomputable def resetDebtI (R : ℝ) (f : ℝ × ℝ → ℝ) (A : ℝ → ℝ) (r eta : ℝ) : ℝ :=
  rowI R f r eta - idealI A r eta

noncomputable def resetDebtJ (R : ℝ) (u f : ℝ × ℝ → ℝ) (Gi A : ℝ → ℝ) (r b eta : ℝ) : ℝ :=
  rowJ R u f r eta - idealJ (4 * ·) A r eta + restoreDebtJ Gi A r b eta

noncomputable def resetDebtS (R : ℝ) (u f : ℝ × ℝ → ℝ) (Gi A : ℝ → ℝ) (r b eta : ℝ) : ℝ :=
  rowS R u f r eta - idealS (4 * ·) A r eta + restoreDebtS Gi r b eta

noncomputable def resetDebtP (R : ℝ) (f : ℝ × ℝ → ℝ) (A : ℝ → ℝ) (r eta : ℝ) : ℝ :=
  rowP R f r eta - idealP A r eta

noncomputable def resetDebtJetSize (n : ℕ) (R r b : ℝ) (u f : ℝ × ℝ → ℝ)
    (Gi A : ℝ → ℝ) (eta : ℝ) : ℝ :=
  |iteratedDeriv n (resetDebtM u Gi r b) eta| +
    |iteratedDeriv n (resetDebtI R f A r) eta| +
    |iteratedDeriv n (resetDebtJ R u f Gi A r b) eta| +
    |iteratedDeriv n (resetDebtS R u f Gi A r b) eta| +
    |iteratedDeriv n (resetDebtP R f A r) eta|

noncomputable def vanishingDebtBound (n : ℕ) (B K L BG KA r C : ℝ) : ℝ :=
  (prefixCoefficient n B K L + idealPrefixCoefficient n BG KA) * r +
    (2 ^ n * L * K ^ 2) / C ^ 2 + (5 / 2) * (2 ^ n * KA ^ 2) * r ^ (1 / 5 : ℝ)

noncomputable def restorationBound (n : ℕ) (BG KA delta : ℝ) : ℝ :=
  delta * (1 + 2 * (2 ^ n * KA) + 2 ^ n * (delta + 2 * BG))

theorem resetDebtJetSize_bound {R r b L B K C BG KA delta}
    (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ 1) (hRL : R * r = L)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 1 ≤ C) (hBG : 0 ≤ BG) (hKA : 0 ≤ KA) (hd : 0 ≤ delta)
    {u f} {Gi A}
    (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A)
    n eta
    (hub : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e => u (x, e)) eta| ≤ B)
    (hfb : ∀ x ∈ Ioc (0 : ℝ) r, ∀ k ≤ n, |iteratedDeriv k (fun e => f (x, e)) eta| ≤ K / C)
    (hgb : ∀ k ≤ n, |iteratedDeriv k (fun e => 4 * e) eta| ≤ BG)
    (habound : ∀ k ≤ n, |iteratedDeriv k A eta| ≤ KA)
    (hdef : ∀ k ≤ n, |iteratedDeriv k (fun e => Gi e - 4 * e) eta| ≤ delta) :
    resetDebtJetSize n R r b u f Gi A eta ≤
      vanishingDebtBound n B K L BG KA r C + restorationBound n BG KA delta := by
  have hp := prefixJetSize_bound hR hr.le (hrb.trans hb) hRL hB hK hC hu hf n eta hub hfb
  have hg4 : ContDiff ℝ ∞ (fun e : ℝ => 4 * e) := contDiff_const.mul contDiff_id
  have hi := idealPrefixJetSize_bound hr.le (hrb.trans hb) hBG hKA hg4 hA n eta hgb habound
  have hs := restoreJetSize_bound hr hrb hb hBG hKA hd hGi hA n eta hgb habound hdef
  apply (show resetDebtJetSize n R r b u f Gi A eta ≤ prefixJetSize n R r u f eta +
      idealPrefixJetSize n r (4 * ·) A eta + restoreJetSize n Gi A r b eta by
      obtain ⟨huM, huI, huJ, huS, huP⟩ := rows_contDiff hR hr.le hu hf
      have hg4 : ContDiff ℝ ∞ (fun e : ℝ => 4 * e) := contDiff_const.mul contDiff_id
      obtain ⟨hiM, hiI, hiJ, hiS, hiP⟩ := ideal_rows_contDiff r hg4 hA
      have hrM : ContDiff ℝ ∞ (restoreDebtM Gi r b) :=
        (smooth_parameter_interval hrb (fun x hx e => (restore_local_smooth hGi hA (hr.trans_le hx.1) e).1)).1
      have hrJ : ContDiff ℝ ∞ (restoreDebtJ Gi A r b) :=
        (smooth_parameter_interval hrb (fun x hx e => (restore_local_smooth hGi hA (hr.trans_le hx.1) e).2.1)).1
      have hrS : ContDiff ℝ ∞ (restoreDebtS Gi r b) :=
        (smooth_parameter_interval hrb (fun x hx e => (restore_local_smooth hGi hA (hr.trans_le hx.1) e).2.2)).1
      have hm := abs_jet_sub_add_le huM hiM hrM n eta
      have hi := abs_jet_sub_le huI hiI n eta
      have hj := abs_jet_sub_add_le huJ hiJ hrJ n eta
      have hs := abs_jet_sub_add_le huS hiS hrS n eta
      have hp := abs_jet_sub_le huP hiP n eta
      change |iteratedDeriv n (resetDebtM u Gi r b) eta| ≤ _ at hm
      change |iteratedDeriv n (resetDebtI R f A r) eta| ≤ _ at hi
      change |iteratedDeriv n (resetDebtJ R u f Gi A r b) eta| ≤ _ at hj
      change |iteratedDeriv n (resetDebtS R u f Gi A r b) eta| ≤ _ at hs
      change |iteratedDeriv n (resetDebtP R f A r) eta| ≤ _ at hp
      dsimp [resetDebtJetSize, prefixJetSize, idealPrefixJetSize, restoreJetSize]
      linarith only [hm, hi, hj, hs, hp]).trans
  convert! add_le_add (add_le_add hp hi) hs using 1 ;
    dsimp [vanishingDebtBound, restorationBound] ; ring

theorem vanishingDebtBound_tendsto n B K L BG KA T {P} (hP : P ≠ 0) :
    Tendsto (fun C => vanishingDebtBound n B K L BG KA (separation T C P) C)
      atTop (𝓝 0) := by
  have hi := (separation_tendsto T hP).const_mul (idealPrefixCoefficient n BG KA)
  have hs := (separation_fifth_tendsto T hP).const_mul ((5 / 2) * (2 ^ n * KA ^ 2))
  convert! (((show Tendsto (fun C => prefixCoefficient n B K L * separation T C P +
      (2 ^ n * L * K ^ 2) / C ^ 2) atTop (𝓝 0) by
         have hs : Tendsto (fun C => separation T C P) atTop (𝓝 0) := by
           by_cases hP : P = 0
           · aesop
           · exact separation_tendsto T hP
         have hp := ((tendsto_inv_atTop_zero : Tendsto (fun C : ℝ => C⁻¹) atTop (𝓝 0)).pow 2).const_mul
           (2 ^ n * L * K ^ 2)
         convert! (hs.const_mul (prefixCoefficient n B K L)).add hp using 1 <;> simp)).add hi).add hs using 1
  · grind [vanishingDebtBound]
  · ring_nf

/-! ## Direct adapter from axis and entry jets to the constructed prefix -/

noncomputable def shapeJetConstant (n : ℕ) (Xi T B K : ℝ) : ℝ :=
  K + (n.factorial * exp (T / 10 + B) * B ^ n) / sqrt (2 * Xi)

theorem shapeJetConstant_nonneg n {Xi T B K} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ shapeJetConstant n Xi T B K := by
  unfold shapeJetConstant
  positivity

theorem shapeField_jets_uniform {Xi C T X B K} (hXi : 0 < Xi) (hC : 0 < C)
    (hT : 0 < T) (hX : 0 ≤ X) (hXL : X ≤ Xi * exp T)
    {li} {old} (hli : ContDiff ℝ ∞ li) (hB : 1 ≤ B)
    (hK : 0 ≤ K) n eta
    (hAxis : X ≤ Xi → ∀ k ≤ n, |iteratedDeriv k (fun e => old (X, e)) eta| ≤ K / C)
    (hHold : Xi ≤ X → ∀ e, old (X, e) =
      C⁻¹ * exp (log (X / Xi) / 10 + li e) / sqrt (2 * X))
    (hl : ∀ i ≤ n, |iteratedDeriv i li eta| ≤ B)
    (hf : ∀ i ≤ n, |iteratedDeriv i logShape eta| ≤ B) :
    ∀ k ≤ n, |iteratedDeriv k (fun e => shapeField Xi T li old (X, e)) eta| ≤
      shapeJetConstant n Xi T B K / C := by
  intro k hk
  have hb := shapeField_jet_bound hXi hC hT hX hXL hli hB hK k eta
    (hAxis · k hk) hHold (fun i hi => hl i (hi.trans hk)) (fun i hi => hf i (hi.trans hk))
  apply hb.trans
  unfold shapeJetConstant
  apply div_le_div_of_nonneg_right _ hC.le
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk : (k.factorial : ℝ) ≤ n.factorial) (exp_pos _).le)
    (pow_le_pow_right₀ hB hk) (pow_nonneg (zero_le_one.trans hB) _)
    (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)

noncomputable def scaledFamily (R : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F (R * p.1, p.2)

theorem scaledFamily_contDiff R {F} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (scaledFamily R F) :=
  hF.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

end NavierStokes.ShapeTransition
