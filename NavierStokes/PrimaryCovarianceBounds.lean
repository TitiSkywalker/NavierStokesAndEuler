module

public import NavierStokes.PrimaryPulseBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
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
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Topology.UniformSpace.Matrix
public import NavierStokes.ChartScales
open Real

@[expose] public section

/-!
# Zeroth-order bounds for the actual primary covariance

The covariance is the same normalized-slot integral used by
`PrimaryPulseBounds`. Compact model cone margins, actual Gaussian pulse
integrals, and the native chart scales produce the determinant and inverse
weight bounds. Flat target weights are retained as factors.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.PrimaryCovarianceBounds
open scoped Topology ContDiff BigOperators

abbrev Mat2 := SmoothCovariance.Mat2
abbrev Vec2 := SmoothCovariance.Vec2
abbrev Datum := Mat2 × Vec2

noncomputable local instance : NormedAddCommGroup Mat2 :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℝ))

noncomputable local instance : NormedSpace ℝ Mat2 :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℝ))

theorem slotCutoff_bounds {r} (hr : 1 ≤ r) :
    PulseCovariance.CutoffBounds r (GaussianTailFlat.slotCutoff (r ^ 2)) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hr : 0 < r)
  refine ⟨(GaussianTailFlat.slotCutoff_contDiff _).continuous, ?_, ?_, ?_⟩
  · intro v
    exact (abs_of_nonneg (GaussianTailFlat.profile_mem_Icc _).1).trans_le
      (GaussianTailFlat.profile_mem_Icc _).2
  · intro v hv
    apply GaussianTailFlat.slotCutoff_zero hr2
    by_contra h
    have hb := abs_lt.1 (lt_of_not_ge h)
    apply hv
    constructor <;> linarith [hb.1, hb.2]
  · intro v hv
    apply GaussianTailFlat.slotCutoff_one hr2
    apply abs_le.2
    constructor <;> linarith [hv.1, hv.2]

/-! ## Native chart scale and the positive scalar column sizes -/

noncomputable def slotRadius (r0 h : ℝ) (n : ℕ) : ℝ :=
  sqrt (ChartScales.slotLength r0 h n)

theorem slotLength_pos {r0} (hr0 : 0 < r0) h n :
    0 < ChartScales.slotLength r0 h n :=
  div_pos (by positivity) (ChartScales.timeCoefficient_pos h n)

theorem slotRadius_pos {r0} (hr0 : 0 < r0) h n :
    0 < slotRadius r0 h n := sqrt_pos.2 (slotLength_pos hr0 h n)

theorem slotRadius_sq {r0} (hr0 : 0 < r0) h n :
    slotRadius r0 h n ^ 2 = ChartScales.slotLength r0 h n :=
  sq_sqrt (slotLength_pos hr0 h n).le

theorem chart_scalar_factor_bounds {r0 h} (hr0 : 0 < r0) (hh : 0 ≤ h)
    {n} (hn : 4 ≤ n) :
    sqrt (2 * r0 / ChartScales.Tg) ≤
      sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n * slotRadius r0 h n ∧
    sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n * slotRadius r0 h n ≤
      sqrt (2 * r0) := by
  let c := ChartScales.timeCoefficient h n
  let S := ChartScales.S n
  let R := sqrt S * c * slotRadius r0 h n
  have hc : 0 < c := ChartScales.timeCoefficient_pos h n
  have hS : 0 < S := ChartScales.S_pos (by omega)
  have hr : 0 < slotRadius r0 h n := slotRadius_pos hr0 h n
  have hTg : 0 < ChartScales.Tg := ChartScales.Tg_pos
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hSc : 1 / ChartScales.Tg ≤ S * c ∧ S * c ≤ 1 := by
    have hb := ChartScales.timeCoefficient_bounds h hh hn
    constructor
    · apply (div_le_iff₀ ChartScales.Tg_pos).2
      have ht := (div_le_iff₀ (mul_pos ChartScales.Tg_pos hS)).1 hb.1
      dsimp [S, c] at *
      linarith
    · have ht := (le_div_iff₀ hS).1 hb.2
      linarith
  have hC : R ^ 2 = 2 * r0 * (S * c) := by
    dsimp [R]
    calc
      _ = (sqrt S) ^ 2 * c ^ 2 * slotRadius r0 h n ^ 2 := by ring
      _ = S * c ^ 2 * ChartScales.slotLength r0 h n := by
        rw [sq_sqrt hS.le, slotRadius_sq hr0]
      _ = (c * ChartScales.slotLength r0 h n) * (S * c) := by ring
      _ = _ := by rw [(fun (r0 h : ℝ) n ↦ show ChartScales.timeCoefficient h n * ChartScales.slotLength r0 h n = 2 * r0 by exact mul_div_cancel₀ _ (ChartScales.timeCoefficient_pos h n).ne')]
  have hD : 2 * r0 / ChartScales.Tg ≤ R ^ 2 := by grind [mul_one_div, mul_le_mul_of_nonneg_left]
  have hB : R ^ 2 ≤ 2 * r0 := by aesop
  constructor
  · have hs := sq_sqrt (show 0 ≤ 2 * r0 / ChartScales.Tg by positivity)
    have hA := sqrt_nonneg (2 * r0 / ChartScales.Tg)
    change sqrt (2 * r0 / ChartScales.Tg) ≤ R
    nlinarith only [hr0, hr, hTg, hR, hSc, hC, hD, hB, hs, hA]
  · have hs := sq_sqrt (show 0 ≤ 2 * r0 by positivity)
    have hA := sqrt_nonneg (2 * r0)
    change R ≤ sqrt (2 * r0)
    nlinarith

noncomputable def scalarLower (kappa r0 a B : ℝ) : ℝ :=
  kappa * PulseCovariance.PulseBounds.lowerMassConstant a B * sqrt (2 * r0 / ChartScales.Tg)

noncomputable def scalarUpper (kappa r0 A b : ℝ) : ℝ :=
  kappa * (A ^ 2 * sqrt (Real.pi / (2 * b))) * sqrt (2 * r0)

theorem eventually_slotRadius_large {r0 h} (hr0 : 0 < r0) (hh : 0 ≤ h) R :
    ∃ N, 4 ≤ N ∧ ∀ n, N ≤ n → R ≤ slotRadius r0 h n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 0 (R / sqrt (2 * r0)))
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro n hn
  apply (show R ≤ sqrt (2 * r0) * n by
      have hx := (div_le_iff₀ (sqrt_pos.2 (by positivity) : 0 < sqrt (2 * r0))).1 ((le_max_right _ _).trans (hN.trans (show (N : ℝ) ≤ n by exact_mod_cast (le_max_right _ _).trans hn)) : R / sqrt (2 * r0) ≤ n)
      linarith).trans
  have hA := (ChartScales.slotLength_bounds r0 h hr0.le hh ((le_max_left _ _).trans hn : 4 ≤ n)).1
  have hsq := slotRadius_sq hr0 h n
  have hr := (slotRadius_pos hr0 h n).le
  have hs := sq_sqrt (show 0 ≤ 2 * r0 by positivity)
  dsimp [ChartScales.S] at hA
  nlinarith [sq_nonneg (sqrt (2 * r0) * n - slotRadius r0 h n)]

/-! ## The actual pair matrix -/

noncomputable def normalizedPair (P : Fin 2 → PartitionedCovariance.Pulse) : Mat2 :=
  fun i j => PulseCovariance.normalizedColumn (P j).ψ (P j).x (P j).t i

noncomputable def pairScales (kappa : ℝ) (ci : Vec2) (P : Fin 2 → PartitionedCovariance.Pulse) : Vec2 :=
  fun j => kappa * ci j * PulseCovariance.mass (P j).ψ (P j).x

theorem normalizedPair_entry_error {r a A b B E D}
    P
    (hP : ∀ j, PulseCovariance.PulseBounds r a A b B (P j).ψ (P j).x)
    (H0 : Mat2) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hratio : ∀ j i v, v ∈ Icc 0 (r ^ 2) →
      |(P j).t v i / (P j).x v - H0 i j| ≤
        E / r ^ 2 + D * |v - r ^ 2 / 2| / r ^ 2) i j :
    |normalizedPair P i j - H0 i j| ≤
      (E + D * PulseCovariance.concentrationConstant a A b B) / r := (hP j).averagedDirection_error_order
    ((hP j).ratio_continuousOn
      (fun k => ((continuous_apply k).comp (P j).t_continuous).continuousOn) i)
    hE hD (hratio j i)

/-- Precisely the zeroth-order inputs used by `PrimaryPulseBounds`, with
the stronger inverse lower bound retaining the factor `R`. -/
structure ZeroOrderBounds (R detGap entryBound inverseLower zeta : ℝ) (H : Mat2) (T : Vec2) : Prop where
  determinant : detGap ≤ |(PrimaryPulseBounds.normalizedMatrix R H).det|
  entries : ∀ i j, |R * H i j| ≤ entryBound
  weights : ∀ j, inverseLower * R * zeta ≤ SmoothCovariance.weights H T j

theorem ZeroOrderBounds.weight_lower {R detGap entryBound inverseLower zeta}
    {H} {T} (h : ZeroOrderBounds R detGap entryBound inverseLower zeta H T)
    (hR : 1 ≤ R) (ha : 0 ≤ inverseLower) (hzeta : 0 ≤ zeta) j :
    inverseLower * zeta ≤ SmoothCovariance.weights H T j := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hR) hzeta).trans (h.weights j)

theorem ZeroOrderBounds.weights_pos {R detGap entryBound inverseLower zeta}
    {H} {T} (h : ZeroOrderBounds R detGap entryBound inverseLower zeta H T)
    (hR : 0 < R) (ha : 0 < inverseLower) (hzeta : 0 < zeta) j :
    0 < SmoothCovariance.weights H T j :=
  (mul_pos (mul_pos ha hR) hzeta).trans_le (h.weights j)

theorem ZeroOrderBounds.strictCone {R detGap entryBound inverseLower zeta}
    {H} {T} (h : ZeroOrderBounds R detGap entryBound inverseLower zeta H T)
    (hR : 0 < R) (ha : 0 < inverseLower) (hzeta : 0 < zeta) :
    SmoothCovariance.StrictCone H T := by grind [SmoothCovariance.weights_pos_iff, h.weights_pos]

/-- For the actual native pair, all uniform zeroth-order constants are
chosen before the band. Only pointwise pulse and normalized-direction
estimates are inputs; no integrated matrix margin is assumed. -/
theorem compact_chart_pair_bounds {X} [TopologicalSpace X] {K}
    (hK : IsCompact K) (H0 : X → Mat2) (T0 : X → Vec2)
    (hH0 : ∀ i j, ContinuousOn (H0 · i j) K)
    (hT0 : ∀ i, ContinuousOn (T0 · i) K)
    (hcone : ∀ p ∈ K, SmoothCovariance.StrictCone (H0 p) (T0 p))
    (vr vt : TorusInverse.Plane) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    {r0 h a A b B E D} (hr0 : 0 < r0) (hh : 0 ≤ h)
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    ∃ N, 4 ≤ N ∧ ∃ detGap entryBound inverseLower,
      0 < detGap ∧ 1 ≤ entryBound ∧ 0 < inverseLower ∧
      ∀ n, N ≤ n → ∀ p ∈ K, ∀ P,
        (∀ j, PulseCovariance.PulseBounds (slotRadius r0 h n) a A b B (P j).ψ (P j).x) →
        (∀ j i v, v ∈ Icc 0 (ChartScales.slotLength r0 h n) →
          |(P j).t v i / (P j).x v - H0 p i j| ≤ E / ChartScales.slotLength r0 h n +
            D * |v - ChartScales.slotLength r0 h n / 2| / ChartScales.slotLength r0 h n) →
        ∀ zeta, 0 ≤ zeta →
        ZeroOrderBounds (sqrt (ChartScales.S n)) detGap entryBound inverseLower zeta
          (PartitionedCovariance.pairMatrix vr vt r0 (fun _ => ChartScales.timeCoefficient h n) P)
          (FlatCovariance.scaledTarget zeta (T0 p)) := by
  obtain ⟨rho, delta, M, hJ, hG, hM, hT⟩ : ∃ rho delta M, 0 < rho ∧ 0 < delta ∧ 1 ≤ M ∧
      ∀ p ∈ K, ∀ H, (∀ i j, |H i j - H0 p i j| ≤ rho) →
        delta ≤ |H.det| ∧ (∀ j, delta ≤ SmoothCovariance.weights H (T0 p) j) ∧
          (∀ i j, |H i j| ≤ M) := by
    let f : X → Datum := fun p => (H0 p, T0 p)
    let A : Set Datum := f '' K
    have hA : IsCompact A := hK.image_of_continuousOn ((continuousOn_pi.2 (fun i => continuousOn_pi.2 (hH0 i))).prodMk
        (continuousOn_pi.2 hT0) : ContinuousOn f K)
    obtain ⟨rho, hJ, hU⟩ := SmoothCovariance.compact_perturbation_stability hA (show A ⊆ SmoothCovariance.strictConeRegion by
        rintro z ⟨p, hp, rfl⟩
        exact hcone p hp)
    let B : Set Datum := (fun z => z.1 + z.2) ''
      (A ×ˢ Metric.closedBall 0 rho)
    have hB : IsCompact B :=
      (hA.prod (isCompact_closedBall (0 : Datum) rho)).image (continuous_fst.add continuous_snd)
    obtain ⟨delta, hG, hL⟩ := SmoothCovariance.compact_uniform_positive hB (fun i j =>
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).continuousOn : ∀ i j, ContinuousOn (fun z => z.1 i j) B) (fun i =>
        ((continuous_apply i).comp continuous_snd).continuousOn : ∀ i, ContinuousOn (fun z => z.2 i) B) (show ∀ z ∈ B, SmoothCovariance.StrictCone z.1 z.2 by
        rintro z ⟨⟨a, e⟩, ⟨ha, he⟩, rfl⟩
        apply hU a ha (a + e)
        change dist (a + e) a ≤ rho
        rw [dist_eq_norm, (show (a + e) - a = e by abel)]
        simpa [Metric.mem_closedBall, dist_zero_right] using he)
    obtain ⟨M0, hM0⟩ := hB.exists_bound_of_continuousOn
      (continuous_fst.continuousOn : ContinuousOn (fun z => z.1) B)
    refine ⟨rho, delta, max 1 M0, hJ, hG, le_max_left _ _, ?_⟩
    intro p hp H hV
    have hO : (H, T0 p) ∈ B := by
      refine ⟨((H0 p, T0 p), (H, T0 p) - (H0 p, T0 p)), ?_, ?_⟩
      · exact ⟨mem_image_of_mem f hp, by
          simpa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] using (show dist (H, T0 p) (H0 p, T0 p) ≤ rho by
              rw [dist_prod_same_right]
              apply (dist_pi_le_iff hJ.le).2
              intro i
              apply (dist_pi_le_iff hJ.le).2
              intro j
              simpa [dist_eq] using hV i j)⟩
      · dsimp
        abel
    refine ⟨(hL _ hO).1, (hL _ hO).2, ?_⟩
    intro i j
    exact (norm_le_pi_norm (H i) j).trans
      ((norm_le_pi_norm H i).trans ((hM0 _ hO).trans (le_max_right _ _)))
  let kappa := PartitionedCovariance.nativePrefactor vr vt r0
  have hC : 0 < kappa := PartitionedCovariance.nativePrefactor_pos hdet hr0
  let lo := scalarLower kappa r0 a B
  let hi := scalarUpper kappa r0 A b
  have hlo : 0 < lo := (fun {kappa r0 a B : ℝ} (hC : 0 < kappa) (hr0 : 0 < r0) (ha : 0 < a) ↦ show 0 < scalarLower kappa r0 a B by
      unfold scalarLower PulseCovariance.PulseBounds.lowerMassConstant
      have hTg := ChartScales.Tg_pos
      positivity) hC hr0 ha
  have hhi : 0 < hi := (fun {kappa r0 A b : ℝ} (hC : 0 < kappa) (hr0 : 0 < r0)
      (hA : 0 < A) (hb : 0 < b) ↦ show 0 < scalarUpper kappa r0 A b by
      unfold scalarUpper
      positivity) hC hr0 hA hb
  let Q := E + D * |PulseCovariance.concentrationConstant a A b B|
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨N, hN4, hN⟩ := eventually_slotRadius_large hr0 hh (max 1 (Q / rho))
  refine ⟨N, hN4, lo ^ 2 * delta, max 1 (hi * M), delta / hi,
    by positivity, le_max_left _ _, div_pos hG hhi, ?_⟩
  intro n hn p hp P hP hX zeta hI
  have hr : 0 < slotRadius r0 h n := slotRadius_pos hr0 h n
  obtain ⟨hd, hw, he⟩ := hT p hp (normalizedPair P) (fun (i j : Fin 2) ↦ show |normalizedPair P i j - H0 p i j| ≤ rho by
      apply (normalizedPair_entry_error P hP (H0 p) hE hD
          (by simpa [slotRadius_sq hr0] using hX) i j).trans
      apply le_trans _ (show Q / slotRadius r0 h n ≤ rho by
          apply (div_le_iff₀ hr).2
          have ht := (div_le_iff₀ hJ).1 ((le_max_right _ _).trans (hN n hn) : Q / rho ≤ slotRadius r0 h n)
          linarith)
      apply div_le_div_of_nonneg_right _ hr.le
      exact add_le_add_right (mul_le_mul_of_nonneg_left (le_abs_self _) hD) _)
  have hR : 0 < sqrt (ChartScales.S n) := sqrt_pos.2 (ChartScales.S_pos (by omega))
  have hH := (fun H T c
      {R lo hi delta M zeta : ℝ} (hR : 0 < R) (hlo : 0 < lo) (hhi : 0 < hi)
      (hG : 0 < delta) (hI : 0 ≤ zeta)
      (hc : ∀ j, lo ≤ R * c j ∧ R * c j ≤ hi)
      (hdet : delta ≤ |H.det|) (hw : ∀ j, delta ≤ SmoothCovariance.weights H T j)
      (hW : ∀ i j, |H i j| ≤ M) ↦ show lo ^ 2 * delta ≤ |(PrimaryPulseBounds.normalizedMatrix R (FlatCovariance.columns H c)).det| ∧
        (∀ i j, |R * FlatCovariance.columns H c i j| ≤ hi * M) ∧
        (∀ j, (delta / hi) * R * zeta ≤ SmoothCovariance.weights
          (FlatCovariance.columns H c) (FlatCovariance.scaledTarget zeta T) j) by
      have hF (j : Fin 2) : 0 < c j := pos_of_mul_pos_right (hlo.trans_le (hc j).1) hR.le
      refine ⟨?_, ?_, ?_⟩
      · rw [(fun R H c ↦ show PrimaryPulseBounds.normalizedMatrix R (FlatCovariance.columns H c) =
            FlatCovariance.columns H (R * c ·) by
          ext i j
          simp [PrimaryPulseBounds.normalizedMatrix, FlatCovariance.columns]
          ring), FlatCovariance.determinant_columns, abs_mul, abs_mul,
          abs_of_pos (mul_pos hR (hF 0)), abs_of_pos (mul_pos hR (hF 1))]
        exact mul_le_mul (show lo ^ 2 ≤ (R * c 0) * (R * c 1) by
            simpa [pow_two] using mul_le_mul (hc 0).1 (hc 1).1 hlo.le
              (mul_pos hR (hF 0)).le) hdet hG.le
          (mul_nonneg (mul_pos hR (hF 0)).le (mul_pos hR (hF 1)).le)
      · intro i j
        change |R * (c j * H i j)| ≤ _
        rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hR (hF j))]
        exact mul_le_mul (hc j).2 (hW i j) (abs_nonneg _) hhi.le
      · intro j
        rw [FlatCovariance.weights_columns H c T zeta (show H.det ≠ 0 by
            intro hd
            rw [hd, abs_zero] at hdet
            linarith) (fun j ↦ ((hF j).ne' : c j ≠ 0))]
        calc
          (delta / hi) * R * zeta = (R / hi) * zeta * delta := by ring
          _ ≤ (1 / c j) * zeta * delta := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (show R / hi ≤ 1 / c j by
                apply (div_le_div_iff₀ hhi (hF j)).2
                simpa [one_mul] using (hc j).2) hI) hG.le
          _ ≤ (1 / c j) * zeta * SmoothCovariance.weights H T j :=
            mul_le_mul_of_nonneg_left (hw j) (mul_nonneg (div_pos zero_lt_one (hF j)).le hI)
          _ = _ := by ring) (normalizedPair P) (T0 p)
    (pairScales kappa (fun _ => ChartScales.timeCoefficient h n) P)
    hR hlo hhi hG hI (fun j ↦ (((fun {r0 h kappa a A b B : ℝ}
        (hr0 : 0 < r0) (hh : 0 ≤ h) (hC : 0 < kappa) {n : ℕ} (hn : 4 ≤ n)
        {psi x : ℝ → ℝ} (hp : PulseCovariance.PulseBounds (slotRadius r0 h n) a A b B psi x) ↦ show scalarLower kappa r0 a B ≤ sqrt (ChartScales.S n) *
          (kappa * ChartScales.timeCoefficient h n * PulseCovariance.mass psi x) ∧
        sqrt (ChartScales.S n) *
          (kappa * ChartScales.timeCoefficient h n * PulseCovariance.mass psi x) ≤
          scalarUpper kappa r0 A b by
          have hs := chart_scalar_factor_bounds hr0 hh hn
          have hS : 0 ≤ sqrt (ChartScales.S n) := sqrt_nonneg _
          have hc := (ChartScales.timeCoefficient_pos h n).le
          constructor
          · calc
              _ ≤ kappa * PulseCovariance.PulseBounds.lowerMassConstant a B *
                  (sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n * slotRadius r0 h n) :=
                mul_le_mul_of_nonneg_left hs.1 (mul_nonneg hC.le (hp.lowerMassConstant_pos.le))
              _ = (kappa * (sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n)) *
                  (PulseCovariance.PulseBounds.lowerMassConstant a B * slotRadius r0 h n) := by ring
              _ ≤ (kappa * (sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n)) *
                  PulseCovariance.mass psi x := mul_le_mul_of_nonneg_left hp.mass_lower (by positivity)
              _ = _ := by ring
          · calc
              _ = (kappa * (sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n)) *
                  PulseCovariance.mass psi x := by ring
              _ ≤ (kappa * (sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n)) *
                  (A ^ 2 * sqrt (Real.pi / (2 * b)) * slotRadius r0 h n) :=
                mul_le_mul_of_nonneg_left hp.mass_upper (by positivity)
              _ = (kappa * (A ^ 2 * sqrt (Real.pi / (2 * b)))) *
                  (sqrt (ChartScales.S n) * ChartScales.timeCoefficient h n * slotRadius r0 h n) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hC.le (show 0 ≤ A ^ 2 * sqrt (Real.pi / (2 * b)) by positivity))) hr0 hh hC (hN4.trans hn : 4 ≤ n) (hP j)) : lo ≤ sqrt (ChartScales.S n) *
      pairScales kappa (fun _ => ChartScales.timeCoefficient h n) P j ∧
      sqrt (ChartScales.S n) * pairScales kappa (fun _ => ChartScales.timeCoefficient h n) P j ≤ hi)) hd hw he
  rw [(fun {r a A b B : ℝ}
      P
      (hP : ∀ j, PulseCovariance.PulseBounds r a A b B (P j).ψ (P j).x)
      (vr vt : TorusInverse.Plane) r0 ci ↦ show PartitionedCovariance.pairMatrix vr vt r0 ci P =
        FlatCovariance.columns (normalizedPair P)
          (pairScales (PartitionedCovariance.nativePrefactor vr vt r0) ci P) by
      ext i j
      change PartitionedCovariance.nativePrefactor vr vt r0 * PulseCovariance.actualColumn
        (ci j) (P j).ψ (P j).x (P j).t i = _
      rw [(congrFun ((hP j).actualColumn_factorization (ci j) (P j).t) i)]
      dsimp [FlatCovariance.columns, normalizedPair, pairScales]
      ring) P hP vr vt r0]
  exact ⟨hH.1, fun i j => (hH.2.1 i j).trans (le_max_right _ _), hH.2.2⟩

/-! ## Uniform constants for the actual reference envelopes -/

/-- Compact positive reference parameters give one spectral gap and two
Gaussian constants, chosen independently of every slot length. -/
theorem compact_reference_bounds {X} [TopologicalSpace X] {K}
    (hK : IsCompact K) (lam u : X → ℝ)
    (hlam : ContinuousOn lam K) (hu : ContinuousOn u K)
    (hlampos : ∀ p ∈ K, 0 < lam p) (hupos : ∀ p ∈ K, 0 < u p) :
    ∃ gap b B, 0 < gap ∧ 0 < b ∧ 0 < B ∧
      ∀ p ∈ K, ∀ L, 0 < L → ∀ v ∈ Icc 0 L,
        gap ≤ ViscousPropagator.referenceEigenvalue (lam p) (u p) L v ∧
          exp (-B * (v - L / 2) ^ 2 / L) ≤
            PrimaryPulseBounds.referenceP (lam p) (u p) L v ∧
          PrimaryPulseBounds.referenceP (lam p) (u p) L v ≤
            exp (-b * (v - L / 2) ^ 2 / L) := by
  let g := fun p => lam p / sqrt (1 + (3 * u p / 2) ^ 2)
  let blo := fun p => u p * GaussianEnvelope.referenceMinSlope (lam p) (u p) / 2
  let bhi := fun p => u p * GaussianEnvelope.referenceMaxSlope (lam p) (u p) / 2
  have hE : ContinuousOn (fun p => (1 + u p ^ 2) * sqrt (1 + u p ^ 2)) K :=
    (continuousOn_const.add (hu.pow 2)).mul (continuousOn_const.add (hu.pow 2)).sqrt
  obtain ⟨gap, hF, hC⟩ := hK.exists_forall_le' (show ContinuousOn g K by
      exact hlam.div ((continuousOn_const.add (((continuousOn_const.mul hu).div_const 2).pow 2)).sqrt)
        (fun p _ => (PulseGrowth.radius_pos _).ne'))
    (fun p hp => div_pos (hlampos p hp) (PulseGrowth.radius_pos _))
  obtain ⟨b, hb, hD⟩ := hK.exists_forall_le' (show ContinuousOn blo K by
      exact (hu.mul ((hlam.mul hu).div hE
        (fun p _ => (PulseGrowth.dampingDenominator_pos _).ne'))).div_const 2)
    (fun p hp => div_pos (mul_pos (hupos p hp)
      (GaussianEnvelope.referenceMinSlope_pos (hlampos p hp) (hupos p hp))) (by norm_num))
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn (show ContinuousOn bhi K by
      exact (hu.mul (((continuousOn_const.mul hlam).mul hu).div_const 2 |>.add
        (((continuousOn_const.mul hlam).mul hu).div hE
          (fun p _ => (PulseGrowth.dampingDenominator_pos _).ne')))).div_const 2)
  refine ⟨gap, b, 1 + |B0|, hF, hb, by positivity, ?_⟩
  intro p hp L hL v hv
  have hA := GaussianEnvelope.reference_gaussian_bounds (hlampos p hp) (hupos p hp) hL hv
  have hB : 0 ≤ (v - L / 2) ^ 2 / L := div_nonneg (sq_nonneg _) hL.le
  refine ⟨(hC p hp).trans
    (PrimaryODE.referenceEigenvalue_lower (hlampos p hp) (hupos p hp).le hL hv), ?_, ?_⟩
  · apply le_trans _ hA.1
    apply exp_le_exp.2
    have ht := mul_le_mul_of_nonneg_right (neg_le_neg (show bhi p ≤ 1 + |B0| by
        have ht := hB0 p hp
        rw [norm_eq_abs] at ht
        exact (le_abs_self _).trans (ht.trans (by linarith [le_abs_self B0])))) hB
    dsimp [bhi] at ht
    convert! ht using 1 <;> ring
  · apply hA.2.trans
    apply exp_le_exp.2
    have ht := mul_le_mul_of_nonneg_right (neg_le_neg (hD p hp)) hB
    dsimp [blo] at ht
    convert! ht using 1 <;> ring

theorem eventually_slow_large C :
    ∃ N, 4 ≤ N ∧ ∀ n, N ≤ n → C ≤ ChartScales.S n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 C)
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 4 N).trans hn
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans (hN.trans hNn)
  have hCn : C ≤ n := (le_max_right _ _).trans (hN.trans hNn)
  change C ≤ (n : ℝ) ^ 2
  nlinarith

noncomputable def primaryLower (C D L : ℝ) : ℝ := exp (-(D + 2 * C) * L) / 2
noncomputable def primaryUpper (C D L : ℝ) : ℝ := 3 * exp ((D + 2 * C) * L) / 2

theorem primaryLower_pos C D L : 0 < primaryLower C D L := by
  unfold primaryLower
  positivity

theorem primaryUpper_pos C D L : 0 < primaryUpper C D L := by
  unfold primaryUpper
  positivity

section CanonicalPrimary

variable {Q : Type} [NormedAddCommGroup Q]

theorem canonicalPrimaryPulse_ratio
    d lam u {L} hL
    U hA
    (p : Q) hp (hk : d.Kinematics p (Icc 0 L)) {v} (hv : v ∈ Icc 0 L)
    i :
    (PrimaryPulseBounds.canonicalPrimaryPulse d lam u hL U hA p hp hk).t v i /
        (PrimaryPulseBounds.canonicalPrimaryPulse d lam u hL U hA p hp hk).x v =
      PrimaryPulseBounds.normalizedPulse d lam u L (p, v / L) i.succ /
        PrimaryPulseBounds.normalizedPulse d lam u L (p, v / L) 0 := by
  rw [PrimaryPulseBounds.canonicalPrimaryPulse_x d lam u hL U hA p hp hk hv,
    PrimaryPulseBounds.canonicalPrimaryPulse_t d lam u hL U hA p hp hk hv]
  simp [PrimaryPulseBounds.normalizedPulse, (show L * (v / L) = v by field_simp)]
  rw [PrimaryPulseBounds.fundamental_eq_primary hL U hA hp hv]

/-- The cutoff and the radial component of the canonical primary satisfy
the covariance pulse bounds. The radial estimate is derived from the
actual homogeneous ODE, using only its coefficient errors and the scalar
reference envelope. -/
theorem canonicalPrimaryPulse_bounds
    d lam u {L r} hL
    (hr : 1 ≤ r) (hrsq : r ^ 2 = L)
    U hA
    (p : Q) hp (hk : d.Kinematics p (Icc 0 L))
    {gap b B S C D K} (hgap : 0 < gap) (hb : 0 < b) (hB : 0 < B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 < S)
    (hlarge : 2 * GrowingMode.coneConstant gap C ≤ S) (hslot : L ≤ K * S)
    (heigen : ∀ v ∈ Icc 0 L,
      d.eigenvalue (p, v) = ViscousPropagator.referenceEigenvalue lam u L v)
    (herr : ∀ v ∈ Icc 0 L,
      |d.error11 (p, v)| ≤ C / S ∧ |d.error12 (p, v)| ≤ C / S ∧
      |d.error21 (p, v)| ≤ C / S ∧ |d.error22 (p, v)| ≤ C / S)
    (hvisc : ∀ v ∈ Icc 0 L,
      |d.viscosity (p, v) - ViscousPropagator.referenceViscosity lam u L v| ≤ D / S)
    (hreference : ∀ v ∈ Icc 0 L,
      gap ≤ ViscousPropagator.referenceEigenvalue lam u L v ∧
        exp (-B * (v - L / 2) ^ 2 / L) ≤ PrimaryPulseBounds.referenceP lam u L v ∧
        PrimaryPulseBounds.referenceP lam u L v ≤ exp (-b * (v - L / 2) ^ 2 / L)) :
    PulseCovariance.PulseBounds r (primaryLower C D K) (primaryUpper C D K) b B
      (PrimaryPulseBounds.canonicalPrimaryPulse d lam u hL U hA p hp hk).ψ
      (PrimaryPulseBounds.canonicalPrimaryPulse d lam u hL U hA p hp hk).x := by
  have hE := PrimaryODE.primary_bounds hL.le d
    (PrimaryPulseBounds.referenceP lam u L ·.2) hA hp hgap hC hD hS hlarge
    (by simpa [sub_zero] using hslot) (ViscousPropagator.referenceViscosity lam u L)
    (fun v hv => by rw [heigen v hv]; exact (hreference v hv).1) herr hvisc
    (fun v _ => PrimaryPulseBounds.referenceP_pos lam u L v) (fun v hv ↦ show HasDerivAt (PrimaryPulseBounds.referenceP lam u L)
        ((d.eigenvalue (p, v) - ViscousPropagator.referenceViscosity lam u L v) *
          PrimaryPulseBounds.referenceP lam u L v) v by
        rw [heigen v hv]
        exact PrimaryPulseBounds.referenceP_hasDerivAt lam u L v)
  apply PulseCovariance.pulseBounds_of_envelope hr (primaryLower_pos _ _ _)
    (primaryUpper_pos _ _ _) hb hB
    (P := PrimaryPulseBounds.referenceP lam u L)
  · change PulseCovariance.CutoffBounds r (GaussianTailFlat.slotCutoff L)
    rw [← hrsq]
    exact slotCutoff_bounds hr
  · exact (PrimaryPulseBounds.canonicalPrimaryPulse d lam u hL U hA p hp hk).x_continuous
  · intro v hv
    rw [hrsq] at hv
    simpa [PulseCovariance.gaussian_eq_length, hrsq] using (hreference v hv).2
  · intro v hv
    rw [hrsq] at hv
    rw [(fun d (lam u : ℝ) {L : ℝ} (hL : 0 < L)
      U hA
      p hp hk {v : ℝ} (hv : v ∈ Icc 0 L) ↦ show (PrimaryPulseBounds.canonicalPrimaryPulse d lam u hL U hA p hp hk).x v =
        PrimaryODE.radialPrimary hL.le d (PrimaryPulseBounds.referenceP lam u L ·.2) p v by
        rw [PrimaryPulseBounds.canonicalPrimaryPulse_x d lam u hL U hA p hp hk hv]
        rfl) d lam u hL U hA p hp hk hv]
    exact ⟨(hE v hv).2.1, (hE v hv).2.2.1⟩

end CanonicalPrimary

section NativePrimary

variable {Q : Type} [NormedAddCommGroup Q]

/-- Pointwise input estimates on the actual moving-frame coefficient.
These are coefficient hypotheses, not bounds on a solution or covariance. -/
structure CoefficientControl (d : PrimaryODE.FrameData Q) (lam u L S C D : ℝ) (p : Q) : Prop where
  eigenvalue : ∀ v ∈ Icc 0 L,
    d.eigenvalue (p, v) = ViscousPropagator.referenceEigenvalue lam u L v
  errors : ∀ v ∈ Icc 0 L,
    |d.error11 (p, v)| ≤ C / S ∧ |d.error12 (p, v)| ≤ C / S ∧
    |d.error21 (p, v)| ≤ C / S ∧ |d.error22 (p, v)| ≤ C / S
  viscosity : ∀ v ∈ Icc 0 L,
    |d.viscosity (p, v) - ViscousPropagator.referenceViscosity lam u L v| ≤ D / S

end NativePrimary

/-! ## Scalar-cone input adapter -/

end NavierStokes.PrimaryCovarianceBounds
