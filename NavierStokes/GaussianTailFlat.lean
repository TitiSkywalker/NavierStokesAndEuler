module

public import NavierStokes.SmoothCutoffs
public import NavierStokes.PulseGrowth
public import NavierStokes.PhysicalGraphBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.WeightedClasses
public import NavierStokes.WeightedRadialPrimitive
open Real

@[expose] public section

/-!
# The actual Gaussian slot-cutoff errors

The profile is a constructed smooth bump, with the plateau and support radii
from Section 8.2.  No error field is set to zero: local vanishing on the plateau,
the Gaussian bound off that plateau, and higher Leibniz estimates are used.
-/

noncomputable section

namespace NavierStokes.GaussianTailFlat

open Set Filter Function
open scoped ContDiff Topology BigOperators

theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-- The fixed profile has plateau radius `1/5` and support radius `1/3`. -/
noncomputable def profileBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 5
  rOut := 1 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def profile : ℝ → ℝ := profileBump

theorem profile_contDiff : ContDiff ℝ ∞ profile := profileBump.contDiff

theorem profile_mem_Icc v : profile v ∈ Icc (0 : ℝ) 1 :=
  ⟨profileBump.nonneg, profileBump.le_one⟩

attribute [local simp] dist_eq

theorem profile_zero {v} (hv : 1 / 3 ≤ |v - 1 / 2|) : profile v = 0 := by
  apply profileBump.zero_of_le_dist
  simpa [profileBump] using hv

theorem profile_eventually_one {v} (hv : |v - 1 / 2| < 1 / 5) :
    profile =ᶠ[𝓝 v] fun _ => 1 := by
  apply profileBump.eventuallyEq_one_of_mem_ball
  simpa [Metric.mem_ball, profileBump] using hv

theorem profile_eventually_zero {v} (hv : 1 / 3 < |v - 1 / 2|) :
    profile =ᶠ[𝓝 v] fun _ => 0 := by
  apply notMem_tsupport_iff_eventuallyEq.1
  change v ∉ tsupport (profileBump : ℝ → ℝ)
  rw [profileBump.tsupport_eq]
  simpa [profileBump] using (not_le.2 hv)

theorem profile_jet_bounded m :
    ∃ C, 0 ≤ C ∧ ∀ v, ‖iteratedFDeriv ℝ m profile v‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((show HasCompactSupport (iteratedDeriv m profile) by
      induction m with
      | zero => exact profileBump.hasCompactSupport
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv)).exists_bound_of_continuous
    (profile_contDiff.continuous_iteratedDeriv m (nat_le_infty m))
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hC v).trans (le_max_left _ _)

noncomputable def slotCutoff (L : ℝ) (v : ℝ) : ℝ := profile (v / L)

theorem slotCutoff_contDiff L : ContDiff ℝ ∞ (slotCutoff L) :=
  profile_contDiff.comp (contDiff_id.div_const L)

theorem slot_normalized_distance {L} (hL : 0 < L) (v : ℝ) :
    |v / L - 1 / 2| = |v - L / 2| / L := by
  have he : v / L - 1 / 2 = (v - L / 2) / L := by
    apply (eq_div_iff hL.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    ring
  rw [he, abs_div, abs_of_pos hL]

theorem slotCutoff_one {L v} (hL : 0 < L) (hv : |v - L / 2| ≤ L / 5) :
    slotCutoff L v = 1 := by
  apply (fun {v : ℝ} (hv : |v - 1 / 2| ≤ 1 / 5) ↦ show profile v = 1 by
      apply profileBump.one_of_mem_closedBall
      simpa [Metric.mem_closedBall, profileBump] using hv)
  rw [slot_normalized_distance hL]
  apply (div_le_iff₀ hL).2
  linarith

theorem slotCutoff_zero {L v} (hL : 0 < L) (hv : L / 3 ≤ |v - L / 2|) :
    slotCutoff L v = 0 := by
  apply profile_zero
  rw [slot_normalized_distance hL]
  apply (le_div_iff₀ hL).2
  linarith

/-! ## Exponential decay along the actual bands -/

/-- Every polynomial in `S=n²` times a Gaussian tail is bounded by every
real power of the actual dyadic `Q=2⁻ⁿ`. No asymptotic surrogate is used. -/
theorem gaussian_beats_Q_power {c} (hc : 0 < c) p (N : ℝ) :
    ∃ C, 0 < C ∧ ∀ n,
      (1 + ChartScales.S n) ^ p * exp (-c * ChartScales.S n) ≤
        C * ChartScales.Q n ^ N := by
  let A : ℝ := N * log 2
  let K : ℝ := A ^ 2 / (2 * c)
  let B : ℝ := ((p.factorial : ℝ) / (c / 2) ^ p) * exp (c / 2)
  refine ⟨B * exp K, by dsimp [B]; positivity, ?_⟩
  intro n
  have hC : A * (n : ℝ) ≤ c / 2 * (n : ℝ) ^ 2 + K := by
    have hs := sq_nonneg (c * (n : ℝ) - A)
    have hc2 : 0 < 2 * c := by positivity
    suffices A * (n : ℝ) - c / 2 * (n : ℝ) ^ 2 ≤ K by linarith
    dsimp [K]
    apply (le_div_iff₀ hc2).2
    linarith
  have hA : exp (-c * ChartScales.S n) ≤
      exp (-(c / 2) * ChartScales.S n) * exp K * ChartScales.Q n ^ N := by
    rw [(fun N n ↦ show ChartScales.Q n ^ N = exp (-(N * log 2) * (n : ℝ)) by
        unfold ChartScales.Q SlotColoring.dyadicQ
        rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring), ← exp_add, ← exp_add]
    apply exp_le_exp.2
    dsimp [ChartScales.S] at *
    linarith
  calc
    _ ≤ (1 + ChartScales.S n) ^ p *
        (exp (-(c / 2) * ChartScales.S n) * exp K * ChartScales.Q n ^ N) :=
      mul_le_mul_of_nonneg_left hA (by unfold ChartScales.S; positivity)
    _ = ((1 + ChartScales.S n) ^ p * exp (-(c / 2) * ChartScales.S n)) *
        exp K * ChartScales.Q n ^ N := by ring
    _ ≤ B * exp K * ChartScales.Q n ^ N := by
      apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos (ChartScales.Q_pos n) _).le
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact (fun {c : ℝ} hc {x : ℝ} (hx : 0 ≤ x) ↦ show (1 + x) ^ p * exp (-c * x) ≤
   ((p.factorial : ℝ) / c ^ p) * exp c by
          have hB : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
          have hb := (div_le_iff₀ hB).1
            (pow_div_factorial_le_exp (c * (1 + x))
              (mul_nonneg hc.le (by linarith : 0 ≤ 1 + x)) p)
          have hp : 0 < c ^ p := pow_pos hc p
          calc
            _ = ((c * (1 + x)) ^ p / c ^ p) * exp (-c * x) := by
              rw [mul_pow, mul_div_cancel_left₀ _ (ne_of_gt hp)]
            _ ≤ ((exp (c * (1 + x)) * p.factorial) / c ^ p) * exp (-c * x) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) (exp_pos _).le
            _ = ((p.factorial : ℝ) / c ^ p) *
                (exp (c * (1 + x)) * exp (-c * x)) := by ring
            _ = _ := by rw [← exp_add]; congr 2; ring) (by linarith : 0 < c / 2) (sq_nonneg (n : ℝ))
    _ = _ := by ring

theorem gaussian_length_comparison {c κ L S} (hc : 0 ≤ c) (hL : κ * S ≤ L) :
    exp (-(c / 25) * L) ≤ exp (-(c * κ / 25) * S) := by
  apply exp_le_exp.2
  linarith [mul_le_mul_of_nonneg_left hL hc]

/-! ## The actual cutoff products and all their stripped derivatives -/

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_jet_bounds {g : ℝ → ℝ}
    (hb : ∀ j, ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C)
    m : ∃ C, 0 ≤ C ∧ ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
  choose C hC hb using hb
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro j hj x
  exact (hb j x).trans (Finset.single_le_sum (fun i _ => hC i)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))

theorem norm_affine_comp_jet_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (A : D →L[ℝ] ℝ) b x j :
    ‖iteratedFDeriv ℝ j (fun y => g (b + A y)) x‖ ≤
      ‖iteratedFDeriv ℝ j g (b + A x)‖ * ‖A‖ ^ j := by
  have hh : ContDiff ℝ ∞ (fun z => g (b + z)) :=
    hg.comp (contDiff_const.add contDiff_id)
  have hd := A.iteratedFDeriv_comp_right hh x (i := j) (nat_le_infty j)
  change ‖iteratedFDeriv ℝ j ((fun z => g (b + z)) ∘ A) x‖ ≤ _
  rw [hd]
  simpa [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using
    (iteratedFDeriv ℝ j (fun z => g (b + z)) (A x)).norm_compContinuousLinearMap_le
      (fun _ => A)

open WeightedClasses

/-- The two excluded errors, retained as actual functions. `θ` is the
normalized slot coordinate `v/L`. -/
noncomputable def cutoffError (L : ℝ) (θ : D → ℝ) (u f : D → E) (x : D) : E :=
  (L⁻¹ * deriv profile (θ x)) • u x + (1 - profile (θ x)) • f x

/-- A slow weight controlled by the actual two-sided exponential-flat edge.
The comparison permits additional cutoffs of size at most one. -/
structure FlatEdges (s : StripData D) where
  leftDecay : ℝ
  rightDecay : ℝ
  left_pos : 0 < leftDecay
  right_pos : 0 < rightDecay
  width : ℝ
  position : D → ℝ
  position_mem : ∀ x ∈ s.domain, position x ∈ Ioo 0 width
  delta_eq : ∀ x ∈ s.domain, s.delta x = WeightedRadialPrimitive.delta width (position x)
  zeta_le : ∀ x ∈ s.domain,
    s.zeta x ≤ WeightedRadialPrimitive.zeta leftDecay rightDecay width (position x)

/-- Only the actual scale identity and a polynomial slow-scale upper bound
are used. The exponent may be any real number. -/
structure BandScaleControl (s : StripData D) where
  power : ℝ
  epsilon_eq : ∀ n, s.epsilon n = ChartScales.Q n ^ power
  constant : ℝ
  constant_one_le : 1 ≤ constant
  degree : ℕ
  slow_le : ∀ n, s.slow n ≤ constant * (1 + ChartScales.S n) ^ degree

/-- Native slot data before restriction to the physical graph.  The cutoff
coordinate is affine, and no spatial derivatives of a band index occur. -/
structure SlotFamily (s : StripData D) where
  length : ℕ → ℝ
  length_pos : ∀ n, 0 < length n
  linear : ℕ → D →L[ℝ] ℝ
  offset : ℕ → ℝ
  linear_bound : ∃ K, 1 ≤ K ∧ ∃ p, ∀ n, ‖linear n‖ ≤ K * s.slow n ^ p
  inverse_length_bound : BandBound s 0 (fun n => (length n)⁻¹)
  length_scale : ℝ
  length_scale_pos : 0 < length_scale
  length_lower : ∀ n, length_scale * ChartScales.S n ≤ length n

namespace SlotFamily

noncomputable def coordinate {s : StripData D} (g : SlotFamily s) (n : ℕ) (x : D) : ℝ :=
  g.offset n + g.linear n x

noncomputable def cutoff {s : StripData D} (g : SlotFamily s) (n : ℕ) (x : D) : ℝ :=
  profile (g.coordinate n x)

noncomputable def error {s : StripData D} (g : SlotFamily s) (u f : ℕ → D → E)
    (n : ℕ) : D → E := cutoffError (g.length n) (g.coordinate n) (u n) (f n)

end SlotFamily

/-- The true native slot length is uniformly comparable from below to
`1+n²`; finitely many small bands are included by a finite minimum. -/
theorem native_slot_length_lower r0 h (hr0 : 0 < r0) (hh : 0 ≤ h) :
    ∃ κ, 0 < κ ∧ ∀ n,
      κ * (1 + ChartScales.S n) ≤ ChartScales.slotLength r0 h n := by
  have hL (n : ℕ) : 0 < ChartScales.slotLength r0 h n :=
    div_pos (mul_pos (by norm_num) hr0) (ChartScales.timeCoefficient_pos h n)
  have hS (n : ℕ) : 0 < 1 + ChartScales.S n := by unfold ChartScales.S; positivity
  obtain ⟨i, hi, hA⟩ := (Finset.range 4).exists_min_image
    (fun n => ChartScales.slotLength r0 h n / (1 + ChartScales.S n))
    (⟨0, by decide⟩)
  refine ⟨min r0 (ChartScales.slotLength r0 h i / (1 + ChartScales.S i)),
    lt_min hr0 (div_pos (hL i) (hS i)), ?_⟩
  intro n
  rcases lt_or_ge n 4 with hn | hn
  · apply (le_div_iff₀ (hS n)).1
    exact (min_le_right _ _).trans (hA n (Finset.mem_range.2 hn))
  · have hSn : 1 ≤ ChartScales.S n := by
      have hnn : (4 : ℝ) ≤ n := by exact_mod_cast hn
      unfold ChartScales.S
      nlinarith
    calc
      _ ≤ r0 * (1 + ChartScales.S n) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hS n).le
      _ ≤ 2 * r0 * ChartScales.S n := by nlinarith
      _ ≤ ChartScales.slotLength r0 h n := (ChartScales.slotLength_bounds r0 h hr0.le hh hn).1

/-- Actual native slots. `η` is the fixed longitudinal coordinate functional;
only the centers depend on the band. Normalizing `v` by `L` cancels `ci`. -/
noncomputable def actualSlotFamily (s : StripData D) (r0 h : ℝ)
    (hr0 : 0 < r0) (hh : 0 ≤ h) (η : D →L[ℝ] ℝ) (center : ℕ → ℝ) : SlotFamily s := by
  let κ := Classical.choose (native_slot_length_lower r0 h hr0 hh)
  have hκ := Classical.choose_spec (native_slot_length_lower r0 h hr0 hh)
  have hL (n : ℕ) : 0 < ChartScales.slotLength r0 h n :=
    div_pos (mul_pos (by norm_num) hr0) (ChartScales.timeCoefficient_pos h n)
  have hκL (n : ℕ) : κ ≤ ChartScales.slotLength r0 h n := by
    apply le_trans _ (hκ.2 n)
    have hn : 0 ≤ ChartScales.S n := sq_nonneg _
    nlinarith [hκ.1]
  refine {
    length := ChartScales.slotLength r0 h
    length_pos := hL
    linear := fun _ => (2 * r0)⁻¹ • η
    offset := fun n => (r0 - center n) / (2 * r0)
    linear_bound := ?_
    inverse_length_bound := ?_
    length_scale := κ
    length_scale_pos := hκ.1
    length_lower := ?_
  }
  · refine ⟨max 1 ‖(2 * r0)⁻¹ • η‖, le_max_left _ _, 0, fun n => ?_⟩
    simpa only [pow_zero, mul_one] using le_max_right 1 ‖(2 * r0)⁻¹ • η‖
  · refine ⟨κ⁻¹, (inv_pos.2 hκ.1).le, 0, fun n => ?_⟩
    simp only [rpow_zero, pow_zero, mul_one, norm_eq_abs,
      abs_of_pos (inv_pos.2 (hL n))]
    simpa only [one_div] using one_div_le_one_div_of_le hκ.1 (hκL n)
  · intro n
    apply le_trans _ (hκ.2 n)
    nlinarith [hκ.1]

@[simp] theorem actualSlotFamily_length s r0 h
    hr0 hh (η : D →L[ℝ] ℝ) center n :
    (actualSlotFamily s r0 h hr0 hh η center).length n = ChartScales.slotLength r0 h n := rfl

/-- The reference Gaussian envelope, extended by zero away from its slot.
This is a weight, not a redefinition of either retained error. -/
noncomputable def referenceSlotEnvelope (lam u L θ : ℝ) : ℝ :=
  if θ ∈ Icc (0 : ℝ) 1 then
    GaussianEnvelope.envelope (GaussianEnvelope.referenceRate lam u L) (L / 2) (L * θ)
  else 0

theorem referenceSlotEnvelope_bound {lam u L}
    (hlam : 0 < lam) (hu : 0 < u) (hL : 0 < L) θ :
    referenceSlotEnvelope lam u L θ ≤
      exp (-(u * GaussianEnvelope.referenceMinSlope lam u / 2) * (θ - 1 / 2) ^ 2 * L) := by
  by_cases hθ : θ ∈ Icc (0 : ℝ) 1
  · rw [referenceSlotEnvelope, ite_eq_left hθ]
    have ht : L * θ ∈ Icc (0 : ℝ) L := ⟨mul_nonneg hL.le hθ.1, by nlinarith [hθ.2]⟩
    apply (GaussianEnvelope.reference_gaussian_bounds hlam hu hL ht).2.trans_eq
    congr 1
    field_simp [hL.ne']
  · rw [referenceSlotEnvelope, ite_eq_right hθ]
    exact (exp_pos _).le

/-! ## Restriction to the actual physical graph and carrier -/

namespace SlotFamily

open PhysicalGraphBounds ProblemStatement

end SlotFamily

/-! ## The two summands separately -/

namespace SlotFamily

private theorem jet_eq_zero_of_eventually {u : D → E} {x}
    (he : u =ᶠ[𝓝 x] fun _ => 0) j : iteratedFDeriv ℝ j u x = 0 := by
  simpa [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply] using
    (by simpa [nhdsWithin_univ] using he : u =ᶠ[𝓝[univ] x] fun _ => 0).iteratedFDerivWithin_eq (𝕜 := ℝ) he.self_of_nhds j

end SlotFamily

end NavierStokes.GaussianTailFlat
