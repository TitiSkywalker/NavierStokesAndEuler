module

public import NavierStokes.UniformCone
public import NavierStokes.FuturePressureBounds
public import NavierStokes.OutgoingHistories
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import NavierStokes.OutgoingPulseBounds
public import NavierStokes.ProfileHistories
public import NavierStokes.SchedulePressure
open Real

@[expose] public section

/-!
# Actual outgoing histories through the axial drop

All lags below include the ideal incoming history. The scalar averages are
integrals of the constructed schedule, and no cone estimate is assumed.
-/

noncomputable section

namespace NavierStokes.OutgoingEntranceCone

open Set Filter MeasureTheory
open scoped Topology ContDiff
open OutgoingSchedule OutgoingTail NaturalAxisData

/-- Exponential averaging with the actual incoming history at clock zero. -/
noncomputable def historyAverage (b : ℝ → ℝ) (b₀ y : ℝ) : ℝ :=
  linearLag (fun _ => 1) b b₀ y

attribute [local simp] primitive

theorem historyAverage_formula b b₀ y :
    historyAverage b b₀ y = exp (-y) *
      (b₀ + ∫ t in (0 : ℝ)..y, exp t * b t) := by
  simp [historyAverage, linearLag]

theorem historyAverage_hasDerivAt {b} (hb : Continuous b) b₀ y :
    HasDerivAt (historyAverage b b₀) (b y - historyAverage b b₀ y) y := by
  unfold historyAverage
  simpa [one_mul] using
    linearLag_hasDerivAt (a := fun _ => (1 : ℝ)) continuous_const hb b₀ y

theorem historyAverage_contDiff {b} (hb : ContDiff ℝ ∞ b) b₀ :
    ContDiff ℝ ∞ (historyAverage b b₀) :=
  linearLag_contDiff contDiff_const hb b₀

theorem historyAverage_nonneg {b} {b₀ y}
    (h₀ : 0 ≤ b₀) (hy : 0 ≤ y) (hb : ∀ t ∈ Icc (0 : ℝ) y, 0 ≤ b t) :
    0 ≤ historyAverage b b₀ y := by
  rw [historyAverage_formula]
  apply mul_nonneg (exp_pos _).le
  exact add_nonneg h₀ (intervalIntegral.integral_nonneg hy
    (fun t ht => mul_nonneg (exp_pos _).le (hb t ht)))

theorem historyAverage_le {b} (hbc : Continuous b) {b₀ K y}
    (h₀ : b₀ ≤ K) (hy : 0 ≤ y) (hb : ∀ t ∈ Icc (0 : ℝ) y, b t ≤ K) :
    historyAverage b b₀ y ≤ K := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hy
    ((continuous_exp.fun_mul hbc).intervalIntegrable 0 y)
    ((continuous_exp.fun_mul continuous_const).intervalIntegrable 0 y)
    (fun t ht => mul_le_mul_of_nonneg_left (hb t ht) (exp_pos _).le)
  rw [intervalIntegral.integral_mul_const, integral_exp] at hi
  simp [exp_zero] at hi
  rw [historyAverage_formula]
  have he : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
  calc
    _ ≤ exp (-y) * (K + (exp y - 1) * K) := by gcongr
    _ = (exp (-y) * exp y) * K := by ring
    _ = K := by rw [he, one_mul]

theorem historyAverage_late {b} (hbc : Continuous b) {b₀ a y}
    (hay : a ≤ y) (hb : ∀ t, a ≤ t → b t = 0) :
    historyAverage b b₀ y = exp (-(y - a)) * historyAverage b b₀ a := by
  have hi := OutgoingPulseBounds.integral_stops (continuous_exp.fun_mul hbc) hay
    (fun t ht => by rw [hb t ht, mul_zero])
  rw [historyAverage_formula, hi, historyAverage_formula]
  have he : exp (-(y - a)) * exp (-a) = exp (-y) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← mul_assoc, he]

/-- The actual average axial coefficient; the incoming value integrates `k=4`. -/
noncomputable def averagedDrop (c : Parameters) : ℝ → ℝ :=
  historyAverage (dropCoefficient c.m) 4

/-- The squared axial history; the incoming value integrates `k²=16`. -/
noncomputable def averagedDropSquare (c : Parameters) : ℝ → ℝ :=
  historyAverage (dropCoefficient c.m · ^ 2) 16

theorem averagedDrop_early c {y} (hy : y ≤ 1) :
    averagedDrop c y = 4 := by
  apply (fun {b : ℝ → ℝ} {b₀ y : ℝ}
      (hb : ∀ t ∈ uIcc (0 : ℝ) y, b t = b₀) ↦ show historyAverage b b₀ y = b₀ by
      rw [historyAverage_formula]
      have he : (∫ t in (0 : ℝ)..y, exp t * b t) = (exp y - 1) * b₀ := by
        calc
          _ = ∫ t in (0 : ℝ)..y, exp t * b₀ :=
            intervalIntegral.integral_congr (fun t ht => by rw [hb t ht])
          _ = _ := by rw [intervalIntegral.integral_mul_const, integral_exp]; simp
      rw [he]
      have hx : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
      calc
        _ = (exp (-y) * exp y) * b₀ := by ring
        _ = b₀ := by rw [hx, one_mul])
  intro t ht
  exact dropCoefficient_early c.m (ht.2.trans (max_le (by norm_num) hy))

theorem averagedDrop_bounds c {y} (hy : 0 ≤ y) :
    0 ≤ averagedDrop c y ∧ averagedDrop c y ≤ 4 := ⟨historyAverage_nonneg (by norm_num) hy (fun t _ => (dropCoefficient_bounds c.m t).1),
    historyAverage_le (dropCoefficient_contDiff c.m_pos).continuous le_rfl hy
      (fun t _ => (dropCoefficient_bounds c.m t).2)⟩

theorem averagedDropSquare_bounds c {y} (hy : 0 ≤ y) :
    0 ≤ averagedDropSquare c y ∧ averagedDropSquare c y ≤ 16 := by
  refine ⟨historyAverage_nonneg (by norm_num) hy (fun t _ => sq_nonneg _),
    historyAverage_le ((dropCoefficient_contDiff c.m_pos).pow 2).continuous le_rfl hy ?_⟩
  intro t _
  nlinarith [(dropCoefficient_bounds c.m t).1, (dropCoefficient_bounds c.m t).2]

noncomputable def shapeGradient (η : ℝ) : ℝ := 2 * η / (1 + η ^ 2)

theorem shapeGradient_contDiff : ContDiff ℝ ∞ shapeGradient :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    (fun η => by positivity)

theorem parameter_square_le_one {η : ℝ} (hη : |η| ≤ 1) : η ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one η).2 hη

theorem eta_shapeGradient_bounds {η} (hη : |η| ≤ 1) :
    η ^ 2 ≤ η * shapeGradient η ∧ η * shapeGradient η ≤ 1 := by
  have hsq := parameter_square_le_one hη
  have hp : 0 < 1 + η ^ 2 := by positivity
  unfold shapeGradient
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hp).2
    linarith [sq_nonneg η, mul_nonneg (sq_nonneg η) (sub_nonneg.2 hsq)]
  · apply (div_le_one hp).2
    linarith

theorem abs_shapeGradient_le η : |shapeGradient η| ≤ 2 * |η| := by
  rw [shapeGradient, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (by positivity : 0 < 1 + η ^ 2)]
  exact div_le_self (by positivity) (by linarith [sq_nonneg η])

theorem dropCoefficient_hasDerivAt {m y} (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (dropCoefficient m)
      (-(4 * deriv sigma (log y / m) / (m * y))) y := by
  have hd := ((sigma_contDiff.differentiable (by simp) (log y / m)).hasDerivAt.comp y
    ((hasDerivAt_log hy.ne').div_const m)).const_sub 1
  have he : dropCoefficient m =ᶠ[𝓝 y] (fun t => 4 * (1 - sigma (log t / m))) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact dropCoefficient_eq hm ht
  convert! (hd.const_mul 4).congr_of_eventuallyEq he using 1
  simp [div_eq_mul_inv, mul_inv_rev]
  ring

noncomputable def dropSpeed (m : ℝ) : ℝ := 4 * stepBound / m

theorem dropSpeed_pos {m} (hm : 0 < m) : 0 < dropSpeed m := by
  unfold dropSpeed
  have := stepBound_ge_one
  positivity

theorem dropCoefficient_deriv_bound {m y} (hm : 0 < m) (hy : 0 < y) :
    |deriv (dropCoefficient m) y| ≤ dropSpeed m / y := by
  rw [(dropCoefficient_hasDerivAt hm hy).deriv, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sigma_derivative_nonneg _))
      (mul_pos hm hy).le)]
  unfold dropSpeed
  rw [div_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sigma_derivative_le _) (by norm_num)) (mul_pos hm hy).le

theorem exists_small_dropSpeed {e} (he : 0 < e) :
    ∃ M, 0 < M ∧ ∀ m, M ≤ m → dropSpeed m ≤ e := by
  refine ⟨4 * stepBound / e + 1, by have := stepBound_ge_one; positivity, ?_⟩
  intro m hm
  have hM : 0 < 4 * stepBound / e := by have := stepBound_ge_one; positivity
  apply (div_le_iff₀ (by linarith : 0 < m)).2
  have hh := (div_le_iff₀ he).1 (show 4 * stepBound / e ≤ m by linarith)
  linarith

/-! ## The actual angular source and its ideal incoming lag -/

noncomputable def transportW (c : Parameters) (h y η : ℝ) : ℝ :=
  1 - L h η * averagedDrop c y

noncomputable def angularRate (c : Parameters) (y : ℝ) : ℝ :=
  1 + slope c.dropLength c.lam y

noncomputable def angularSource (c : Parameters) (h η y : ℝ) : ℝ :=
  -slope c.dropLength c.lam y * transportW c h y η -
    h * (1 - 2 * dropCoefficient c.m y * η ^ 2) +
      (D h + d η * dropCoefficient c.m y) * η * shapeGradient η

noncomputable def idealAngularSource (h η : ℝ) : ℝ :=
  (3 / 5) * (4 * L h η - 1) - h * (1 - 8 * η ^ 2) +
    (D h + 4 * d η) * η * shapeGradient η

noncomputable def idealAngularLag (h η : ℝ) : ℝ := idealAngularSource h η / (8 / 5)

noncomputable def angularLag (c : Parameters) (h η : ℝ) : ℝ → ℝ :=
  linearLag (angularRate c) (angularSource c h η) (idealAngularLag h η)

theorem angularRate_contDiff c : ContDiff ℝ ∞ (angularRate c) :=
  contDiff_const.add (slope_contDiff _ _)

theorem angularSource_contDiff c h η :
    ContDiff ℝ ∞ (angularSource c h η) := by
  unfold angularSource transportW
  have hk := dropCoefficient_contDiff c.m_pos
  have hb := (historyAverage_contDiff (dropCoefficient_contDiff c.m_pos) 4 : ContDiff ℝ ∞ (averagedDrop c))
  exact (((slope_contDiff _ _).neg.mul
    (contDiff_const.sub (contDiff_const.mul hb))).sub
    (contDiff_const.mul (contDiff_const.sub
      ((contDiff_const.mul hk).mul contDiff_const)))).add
    (((contDiff_const.add (contDiff_const.mul hk)).mul contDiff_const).mul contDiff_const)

theorem angularLag_hasDerivAt c h η y :
    HasDerivAt (angularLag c h η)
      (angularSource c h η y - angularRate c y * angularLag c h η y) y :=
  linearLag_hasDerivAt (angularRate_contDiff c).continuous
    (angularSource_contDiff c h η).continuous (idealAngularLag h η) y

theorem angularSource_ideal c h η {y} (hy : y ≤ 0) :
    angularSource c h η y = idealAngularSource h η := by grind [angularSource, transportW, slope_ideal c.dropLength_pos.le hy, idealAngularSource, slope_ideal, c.dropLength_pos, averagedDrop_early, dropCoefficient_early]

theorem natural_L_bounds {h η} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100) (hη : |η| ≤ 1) :
    49 / 50 ≤ L h η ∧ L h η ≤ 1 := by
  have hs := parameter_square_le_one hη
  unfold L
  constructor
  · nlinarith [mul_nonneg hh (sq_nonneg η),
      mul_nonneg hh (sub_nonneg.2 hs)]
  · nlinarith [mul_nonneg hh (sq_nonneg η),
      mul_nonneg hh (sub_nonneg.2 hs)]

theorem idealAngularLag_lower {h η} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100)
    (hη : |η| ≤ 1) : 1 ≤ idealAngularLag h η := by
  have hL := (natural_L_bounds hh hh1 hη).1
  have hJ := (eta_shapeGradient_bounds hη).1
  have hA : 0 ≤ (D h + 4 * d η) * (η * shapeGradient η) := by
    have hd : 0 ≤ d η := by unfold d; linarith [parameter_square_le_one hη]
    have hD : 0 ≤ D h := by unfold D; linarith
    exact mul_nonneg (by positivity) (le_trans (sq_nonneg η) hJ)
  unfold idealAngularLag idealAngularSource
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8 / 5)).2
  linarith [mul_nonneg hh (sq_nonneg η)]

theorem angularRate_bounds c y :
    9 / 10 ≤ angularRate c y ∧ angularRate c y ≤ 8 / 5 := by
  unfold angularRate
  have hb := OutgoingPulseBounds.slope_bounds c y
  constructor <;> linarith [c.lam_lt]

theorem slope_nonneg_before_dropEnd (c : Parameters) {y}
    (hy : y ≤ c.dropLength + 1) : 0 ≤ slope c.dropLength c.lam y := by simp_all [OutgoingSchedule.slope, mul_zero, sub_zero, sigma_zero, mul_nonneg, sub_nonneg, sigma_le_one]

theorem slope_nonpos_after_first_ramp (c : Parameters) {y}
    (hy : 1 ≤ y) : slope c.dropLength c.lam y ≤ 0 := by simp [OutgoingSchedule.slope, sigma_one hy, sub_self, mul_zero, zero_sub, sigma_one, neg_nonpos, mul_nonneg, c.lam_pos, sigma_nonneg]

theorem transportW_bounds c {h y η} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100)
    (hy : 0 ≤ y) (hη : |η| ≤ 1) : -3 ≤ transportW c h y η ∧ transportW c h y η ≤ 1 := by
  have hL := natural_L_bounds hh hh1 hη
  have hk := averagedDrop_bounds c hy
  unfold transportW
  constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ L h η) hk.1,
    mul_le_mul hL.2 hk.2 hk.1 (by norm_num : (0 : ℝ) ≤ 1)]

theorem transportW_second_ramp c {h y η} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : c.dropLength + 1 ≤ y) (hη : |η| ≤ 1) :
    1 / 2 ≤ transportW c h y η := by
  have hL := (natural_L_bounds hh hh1 hη).2
  have hk0 := (averagedDrop_bounds c (y := y) (by linarith [c.dropLength_pos])).1
  have hk : averagedDrop c y ≤ 1 / 2 := by
    have he : exp c.m ≤ y := by dsimp [Parameters.dropLength] at hy; linarith
    have hA := historyAverage_late (dropCoefficient_contDiff c.m_pos).continuous he
      (fun t ht => dropCoefficient_late c.m_pos ht) (b₀ := (4 : ℝ))
    change averagedDrop c y = exp (-(y - exp c.m)) * averagedDrop c (exp c.m) at hA
    rw [hA]
    have hB := (averagedDrop_bounds c (exp_pos c.m).le).2
    have hex : exp (-(y - exp c.m)) ≤ (1 / 8 : ℝ) := by
      rw [exp_neg, ← one_div]
      apply (div_le_iff₀ (exp_pos _)).2
      have hC := add_one_le_exp (y - exp c.m)
      dsimp [Parameters.dropLength] at hy
      norm_num
      linarith
    nlinarith only [exp_pos (-(y - exp c.m)), hy, hk0, he, hA, hB, hex]
  unfold transportW
  linarith [mul_le_mul_of_nonneg_right hL hk0]

theorem angularSource_lower c {h η y} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (_hy : 0 ≤ y) (hη : |η| ≤ 1) :
    (49 / 100) * η ^ 2 - h ≤ angularSource c h η y := by
  have hlW : 0 ≤ -slope c.dropLength c.lam y * transportW c h y η := by
    by_cases hy1 : y ≤ 1
    · have hW : transportW c h y η ≤ 0 := by
        rw [transportW, averagedDrop_early c hy1]
        linarith [(natural_L_bounds hh hh1 hη).1]
      have hl := slope_nonneg_before_dropEnd c (hy1.trans (by linarith [c.dropLength_pos]))
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hl) hW
    · grind [neg_zero, zero_mul, slope_drop, mul_nonneg, neg_nonneg, slope_nonpos_after_first_ramp, transportW_second_ramp, le_of_not_ge]
  have hk := dropCoefficient_bounds c.m y
  have hd : 0 ≤ d η := by unfold d; linarith [parameter_square_le_one hη]
  have hJ := (eta_shapeGradient_bounds hη).1
  have hD : 49 / 100 ≤ D h := by unfold D; linarith
  have hDJ : (49 / 100) * η ^ 2 ≤ (D h + d η * dropCoefficient c.m y) * (η * shapeGradient η) :=
    mul_le_mul (by linarith [mul_nonneg hd hk.1]) hJ (sq_nonneg η)
      (by linarith [mul_nonneg hd hk.1])
  unfold angularSource
  linarith [mul_nonneg hh (mul_nonneg hk.1 (sq_nonneg η))]

theorem primitive_continuous_of_continuous {r} (hr : Continuous r) :
    Continuous (primitive r) := continuous_iff_continuousAt.2 (fun y => (primitive_hasDerivAt hr y).continuousAt)

theorem integral_integratingFactor_rate {r} (hr : Continuous r) y :
    (∫ t in (0 : ℝ)..y, exp (primitive r t) * r t) =
      exp (primitive r y) - 1 := by
  have hd : ∀ t, HasDerivAt (fun x => exp (primitive r x))
      (exp (primitive r t) * r t) t := by
    intro t
    exact (primitive_hasDerivAt hr t).exp
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (((continuous_exp.comp (primitive_continuous_of_continuous hr)).mul hr).intervalIntegrable 0 y)

theorem linearLag_lower_barrier {r b} (hr : Continuous r) (hb : Continuous b)
    {q₀ β κ y} (hy : 0 ≤ y) (hq : β + κ ≤ q₀)
    (hsource : ∀ t ∈ Icc (0 : ℝ) y, r t * β ≤ b t) :
    β + κ * exp (-primitive r y) ≤ linearLag r b q₀ y := by
  have hE := continuous_exp.comp (primitive_continuous_of_continuous hr)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hy
    ((hE.fun_mul (hr.fun_mul continuous_const)).intervalIntegrable 0 y)
    ((hE.fun_mul hb).intervalIntegrable 0 y)
    (fun t ht => mul_le_mul_of_nonneg_left (hsource t ht) (exp_pos _).le)
  have heq : (∫ t in (0 : ℝ)..y, exp (primitive r t) * (r t * β)) =
      (exp (primitive r y) - 1) * β := by
    simp_rw [← mul_assoc]
    rw [intervalIntegral.integral_mul_const, integral_integratingFactor_rate hr]
  simp only [Function.comp_apply] at hi
  rw [heq] at hi
  unfold linearLag
  change _ ≤ exp (-primitive r y) *
    (q₀ + ∫ t in (0 : ℝ)..y, exp (primitive r t) * b t)
  have hc : exp (-primitive r y) * exp (primitive r y) = 1 := by
    rw [← exp_add]; simp
  calc
    _ = exp (-primitive r y) *
        (β + κ + (exp (primitive r y) - 1) * β) := by
      linarith [congrArg (fun t => t * β) hc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hq hi) (exp_pos _).le

theorem slope_integral_upper (c : Parameters) {y} (hy : 0 ≤ y) :
    primitive (slope c.dropLength c.lam) y ≤ 3 / 5 := by
  have hc := (slope_contDiff c.dropLength c.lam).continuous
  have hA : ∀ z, 0 ≤ z → z ≤ 1 →
      (∫ t in (0 : ℝ)..z, slope c.dropLength c.lam t) ≤ 3 / 5 := by
    intro z hz hz1
    have hi := intervalIntegral.integral_mono_on (μ := volume) hz
      (hc.intervalIntegrable 0 z) (continuous_const.intervalIntegrable 0 z)
      (fun t _ => (OutgoingPulseBounds.slope_bounds c t).2)
    simp [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    linarith
  by_cases hy1 : y ≤ 1
  · exact hA y hy hy1
  · have h1y : 1 ≤ y := le_of_not_ge hy1
    have hi := intervalIntegral.integral_mono_on (μ := volume) h1y
      (hc.intervalIntegrable 1 y) (continuous_const.intervalIntegrable 1 y)
      (fun t ht => slope_nonpos_after_first_ramp c ht.1)
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hi
    have hB := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 y)
    have h0 := hA 1 (by norm_num) le_rfl
    change (∫ t in (0 : ℝ)..y, slope c.dropLength c.lam t) ≤ 3 / 5
    linarith

theorem angularRate_primitive_upper c {y} (hy : 0 ≤ y) :
    primitive (angularRate c) y ≤ y + 3 / 5 := by
  rw [(fun c y ↦ show primitive (angularRate c) y =
        y + primitive (slope c.dropLength c.lam) y by
      unfold primitive angularRate
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 y)
        ((slope_contDiff c.dropLength c.lam).continuous.intervalIntegrable 0 y)]
      simp)]
  linarith [slope_integral_upper c hy]

theorem angularSource_barrier c {h η y} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hη : |η| ≤ 1) :
    angularRate c y * (η ^ 2 / 4 - 2 * h) ≤ angularSource c h η y := by
  have hr := angularRate_bounds c y
  have hs := angularSource_lower c hh hh1 hy hη
  have h₁ := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg η)
  have h₂ := mul_le_mul_of_nonneg_right hr.1 hh
  linarith [sq_nonneg η]

theorem angularLag_barrier c {h η y} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hη : |η| ≤ 1) :
    η ^ 2 / 4 - 2 * h + (1 / 2) * exp (-(y + 3 / 5)) ≤ angularLag c h η y := by
  have hA : η ^ 2 / 4 - 2 * h + (1 / 2 : ℝ) ≤ idealAngularLag h η := by grind [idealAngularLag_lower, parameter_square_le_one]
  have hq := linearLag_lower_barrier (angularRate_contDiff c).continuous
    (angularSource_contDiff c h η).continuous hy hA
    (fun t ht => angularSource_barrier c hh hh1 ht.1 hη)
  have he := exp_le_exp.2 (neg_le_neg (angularRate_primitive_upper c hy))
  exact (by linarith : η ^ 2 / 4 - 2 * h + (1 / 2) * Real.exp (-(y + 3 / 5)) ≤
    η ^ 2 / 4 - 2 * h + (1 / 2) * Real.exp (-OutgoingSchedule.primitive (angularRate c) y)).trans hq

noncomputable def coneFloor : ℝ := exp (-(3 / 5 : ℝ)) / 4

theorem coneFloor_pos : 0 < coneFloor := div_pos (exp_pos _) (by norm_num)

/-- The positive angular lag is derived from its incoming ideal integral and
the true source. The constant is absolute and uniform in `P, λ, h, m`. -/
theorem angularLag_lower c {h η y T} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hyT : y ≤ T) (hη : |η| ≤ 1)
    (hhT : h ≤ exp (-(T + 3 / 5)) / 8) :
    coneFloor * (η ^ 2 + exp (-y)) ≤ angularLag c h η y := by
  have hq := angularLag_barrier c hh hh1 hy hη
  have hT : exp (-(T + 3 / 5)) ≤ exp (-(y + 3 / 5)) :=
    exp_le_exp.2 (by linarith)
  have he : exp (-(y + 3 / 5)) = exp (-(3 / 5 : ℝ)) * exp (-y) := by simp [← exp_add]
  have hηc := mul_le_mul_of_nonneg_right (show coneFloor ≤ 1 / 4 by
      have he : exp (-(3 / 5 : ℝ)) ≤ 1 := exp_le_one_iff.2 (by norm_num)
      unfold coneFloor
      linarith) (sq_nonneg η)
  rw [he] at hq hT
  unfold coneFloor at hηc ⊢
  linarith

theorem angularLag_pos c {h η y T} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hyT : y ≤ T) (hη : |η| ≤ 1)
    (hhT : h ≤ exp (-(T + 3 / 5)) / 8) : 0 < angularLag c h η y :=
  (mul_pos coneFloor_pos (add_pos_of_nonneg_of_pos (sq_nonneg η) (exp_pos _))).trans_le
    (angularLag_lower c hh hh1 hy hyT hη hhT)

/-! ## The actual angular-energy history -/

noncomputable def clockEnergy (c : Parameters) (y : ℝ) : ℝ :=
  radialAmplitude c.P c.dropLength c.lam y ^ 2

noncomputable def weightedClockEnergy (c : Parameters) (y : ℝ) : ℝ :=
  exp y * clockEnergy c y

noncomputable def averagedClockEnergy (c : Parameters) : ℝ → ℝ :=
  historyAverage (clockEnergy c) ((5 / 6) * c.P ^ 2)

noncomputable def averagedEnergy (c : Parameters) (y η : ℝ) : ℝ :=
  shape η ^ 2 * averagedClockEnergy c y

theorem clockEnergy_contDiff c : ContDiff ℝ ∞ (clockEnergy c) :=
  (radialAmplitude_contDiff _ _ _).pow 2

theorem clockEnergy_pos c y : 0 < clockEnergy c y :=
  sq_pos_of_pos (mul_pos c.P_pos (exp_pos _))

theorem clockEnergy_initial c : clockEnergy c 0 = c.P ^ 2 := by
  simp [clockEnergy, radialAmplitude, logAmplitude]

theorem weightedClockEnergy_monotone c :
    MonotoneOn (weightedClockEnergy c) (Iic (c.dropLength + 1)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
    ((continuous_exp.fun_mul (clockEnergy_contDiff c).continuous).continuousOn)
    (fun y _ => ((fun c y ↦ show HasDerivAt (weightedClockEnergy c)
        (2 * slope c.dropLength c.lam y * weightedClockEnergy c y) y by
        convert! (Real.hasDerivAt_exp y).mul ((show HasDerivAt (clockEnergy c)
         ((2 * slope c.dropLength c.lam y - 1) * clockEnergy c y) y by
            convert! (radialAmplitude_hasDerivAt c.P c.dropLength c.lam y).pow 2 using 1
            simp [clockEnergy]
            ring)) using 1
        simp [weightedClockEnergy]
        ring) c y).hasDerivWithinAt)
  intro y hy
  have hs := slope_nonneg_before_dropEnd c (interior_subset hy : y ∈ Iic (c.dropLength + 1))
  exact mul_nonneg (mul_nonneg (by norm_num) hs)
    (mul_nonneg (exp_pos y).le (clockEnergy_pos c y).le)

theorem clockEnergy_lower c {y} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) : c.P ^ 2 * exp (-y) ≤ clockEnergy c y := by
  have hm := weightedClockEnergy_monotone c
    (show (0 : ℝ) ≤ c.dropLength + 1 by linarith [c.dropLength_pos]) hy' hy
  simp [weightedClockEnergy, exp_zero, one_mul, clockEnergy_initial] at hm
  have he : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
  have hh := mul_le_mul_of_nonneg_left hm (exp_pos (-y)).le
  linarith [congrArg (fun t => t * clockEnergy c y) he]

theorem averagedClockEnergy_nonneg c {y} (hy : 0 ≤ y) :
    0 ≤ averagedClockEnergy c y :=
  historyAverage_nonneg (by positivity) hy (fun t _ => (clockEnergy_pos c t).le)

theorem averagedClockEnergy_upper c {y} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) :
    averagedClockEnergy c y ≤ (y + 5 / 6) * clockEnergy c y := by
  have hw := weightedClockEnergy_monotone c
  have hA := hw (show (0 : ℝ) ≤ c.dropLength + 1 by linarith [c.dropLength_pos]) hy' hy
  simp only [weightedClockEnergy, exp_zero, one_mul, clockEnergy_initial] at hA
  have hi := intervalIntegral.integral_mono_on (μ := volume) hy
    ((continuous_exp.fun_mul (clockEnergy_contDiff c).continuous).intervalIntegrable 0 y)
    (continuous_const.intervalIntegrable 0 y)
    (fun t ht => hw (ht.2.trans hy') hy' ht.2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, weightedClockEnergy] at hi
  rw [averagedClockEnergy, historyAverage_formula]
  have he : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
  calc
    _ ≤ exp (-y) * ((5 / 6) * (exp y * clockEnergy c y) +
        y * (exp y * clockEnergy c y)) := by gcongr
    _ = (exp (-y) * exp y) * ((y + 5 / 6) * clockEnergy c y) := by ring
    _ = _ := by rw [he, one_mul]

theorem averagedEnergy_upper c {y} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) η :
    averagedEnergy c y η ≤ (y + 5 / 6) * angular c.P c.dropLength c.lam (y, η) ^ 2 := by grind [averagedEnergy, angular, clockEnergy, mul_pow, mul_comm, mul_left_comm, mul_assoc, mul_le_mul_of_nonneg_left, averagedClockEnergy_upper, sq_nonneg]

theorem angular_square_lower (c : Parameters) {y η} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) (hη : |η| ≤ 1) :
    (c.P ^ 2 / 4) * exp (-y) ≤ angular c.P c.dropLength c.lam (y, η) ^ 2 := by
  have hs : (1 / 2 : ℝ) ≤ shape η := by
    unfold shape
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + η ^ 2)).2
    linarith [parameter_square_le_one hη]
  have hm := mul_le_mul (clockEnergy_lower c hy hy') (by nlinarith [shape_pos η] : (1 / 4 : ℝ) ≤ shape η ^ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (clockEnergy_pos c y).le
  simpa [angular, clockEnergy, mul_pow, div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using hm

/-! ## Pressure and the axial lag with the full ideal incoming history -/

noncomputable def pressureClock (c : Parameters) (y : ℝ) : ℝ :=
  (5 / 2) * c.P ^ 2 + (1 / 2) * primitive (clockEnergy c) y

noncomputable def entrancePressure (v : TailData) (y η : ℝ) : ℝ :=
  SchedulePressure.axisPressure v η + shape η ^ 2 * pressureClock v.core y

noncomputable def pressureGradient (v : TailData) (y η : ℝ) : ℝ :=
  deriv (SchedulePressure.axisPressure v) η -
    2 * shapeGradient η * shape η ^ 2 * pressureClock v.core y

theorem shape_hasDerivAt η :
    HasDerivAt shape (-shapeGradient η * shape η) η := by
  have hd := ((hasDerivAt_const η (1 : ℝ)).fun_add ((hasDerivAt_id η).fun_pow 2)).fun_inv
    (by positivity : (1 : ℝ) + η ^ 2 ≠ 0)
  convert! hd using 1
  unfold shape shapeGradient
  field_simp
  ring_nf
  simp ; ring

theorem shapeSquare_hasDerivAt η :
    HasDerivAt (shape · ^ 2) (-2 * shapeGradient η * shape η ^ 2) η := by
  convert! (shape_hasDerivAt η).pow 2 using 1
  ring

theorem pressureClock_hasDerivAt c y :
    HasDerivAt (pressureClock c) ((1 / 2) * clockEnergy c y) y :=
  ((primitive_hasDerivAt (clockEnergy_contDiff c).continuous y).const_mul (1 / 2)).const_add _

theorem entrancePressure_hasDerivAt_eta v y η :
    HasDerivAt (entrancePressure v y) (pressureGradient v y η) η := by
  have hp := ((SchedulePressure.axisPressure_contDiff v).differentiable (by simp) η).hasDerivAt
  convert! hp.add ((shapeSquare_hasDerivAt η).mul_const (pressureClock v.core y)) using 1
  unfold pressureGradient
  ring

theorem entrancePressure_hasDerivAt_y v y η :
    HasDerivAt (entrancePressure v · η)
      ((1 / 2) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) y := by
  convert! ((pressureClock_hasDerivAt v.core y).const_mul (shape η ^ 2)).const_add
    (SchedulePressure.axisPressure v η) using 1
  unfold angular clockEnergy
  ring

theorem pressureGradient_hasDerivAt_y v y η :
    HasDerivAt (pressureGradient v · η)
      (-shapeGradient η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) y := by
  convert! ((pressureClock_hasDerivAt v.core y).const_mul
    (2 * shapeGradient η * shape η ^ 2)).const_sub (deriv (SchedulePressure.axisPressure v) η) using 1
  unfold angular clockEnergy
  ring

theorem averagedDropSquare_hasDerivAt c y :
    HasDerivAt (averagedDropSquare c)
      (dropCoefficient c.m y ^ 2 - averagedDropSquare c y) y :=
  historyAverage_hasDerivAt ((dropCoefficient_contDiff c.m_pos).pow 2).continuous 16 y

theorem averagedEnergy_hasDerivAt_y c y η :
    HasDerivAt (averagedEnergy c · η)
      (angular c.P c.dropLength c.lam (y, η) ^ 2 - averagedEnergy c y η) y := by
  convert! (historyAverage_hasDerivAt (clockEnergy_contDiff c).continuous
    ((5 / 6) * c.P ^ 2) y).const_mul (shape η ^ 2) using 1
  unfold averagedEnergy averagedClockEnergy angular clockEnergy
  ring

theorem averagedEnergy_hasDerivAt_eta c y η :
    HasDerivAt (averagedEnergy c y) (-2 * shapeGradient η * averagedEnergy c y η) η := by
  convert! (shapeSquare_hasDerivAt η).mul_const (averagedClockEnergy c y) using 1
  unfold averagedEnergy
  ring

theorem transportW_hasDerivAt c h y η :
    HasDerivAt (transportW c h · η)
      (-L h η * (dropCoefficient c.m y - averagedDrop c y)) y := by
  have averagedDrop_hasDerivAt (c : Parameters) (y : ℝ) :
      HasDerivAt (averagedDrop c) (dropCoefficient c.m y - averagedDrop c y) y := historyAverage_hasDerivAt (dropCoefficient_contDiff c.m_pos).continuous 4 y
  convert! ((averagedDrop_hasDerivAt c y).const_mul (L h η)).const_sub 1 using 1
  ring

/-- The part of the axial lag arising from the actual mass and squared-axial histories. -/
noncomputable def geometricAxialLag (c : Parameters) (h y η : ℝ) : ℝ :=
  -transportW c h y η * dropCoefficient c.m y * η +
    (4 * h * η ^ 3 - 2 * d η * η) * averagedDropSquare c y

/-- The pressure and angular-energy part of the integrated axial lag. -/
noncomputable def pressureAxialLag (v : TailData) (y η : ℝ) : ℝ :=
  -(2 * v.h * η + d η * shapeGradient η) * averagedEnergy v.core y η +
    4 * A v.h * η * entrancePressure v y η - d η * pressureGradient v y η

noncomputable def axialLag (v : TailData) (y η : ℝ) : ℝ :=
  geometricAxialLag v.core v.h y η + pressureAxialLag v y η

noncomputable def geometricAxialSource (c : Parameters) (h y η : ℝ) : ℝ :=
  -transportW c h y η * deriv (dropCoefficient c.m) y * η -
    A h * (1 - 2 * dropCoefficient c.m y * η ^ 2) * (dropCoefficient c.m y * η) -
      (D h + d η * dropCoefficient c.m y) * η * dropCoefficient c.m y

noncomputable def pressureAxialSource (v : TailData) (y η : ℝ) : ℝ :=
  -d η * pressureGradient v y η + 4 * A v.h * η * entrancePressure v y η +
    η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2

noncomputable def axialSource (v : TailData) (y η : ℝ) : ℝ :=
  geometricAxialSource v.core v.h y η + pressureAxialSource v y η

theorem geometricAxialLag_hasDerivAt c h y η :
    HasDerivAt (geometricAxialLag c h · η)
      (geometricAxialSource c h y η - geometricAxialLag c h y η) y := by
  have hk := ((dropCoefficient_contDiff c.m_pos).differentiable (by simp) y).hasDerivAt
  have hd := (((transportW_hasDerivAt c h y η).fun_neg.fun_mul hk).mul_const η).fun_add
    ((averagedDropSquare_hasDerivAt c y).const_mul (4 * h * η ^ 3 - 2 * d η * η))
  convert! hd using 1
  unfold geometricAxialSource geometricAxialLag transportW A D L d
  ring

theorem pressureAxialLag_hasDerivAt v y η :
    HasDerivAt (pressureAxialLag v · η)
      (pressureAxialSource v y η - pressureAxialLag v y η) y := by
  have hd := (((averagedEnergy_hasDerivAt_y v.core y η).const_mul
    (-(2 * v.h * η + d η * shapeGradient η))).add
    ((entrancePressure_hasDerivAt_y v y η).const_mul (4 * A v.h * η))).sub
      ((pressureGradient_hasDerivAt_y v y η).const_mul (d η))
  convert! hd using 1
  unfold pressureAxialSource pressureAxialLag A
  ring

theorem axialLag_hasDerivAt v y η :
    HasDerivAt (axialLag v · η) (axialSource v y η - axialLag v y η) y := by
  convert! (geometricAxialLag_hasDerivAt v.core v.h y η).add
    (pressureAxialLag_hasDerivAt v y η) using 1
  unfold axialSource axialLag
  ring

/-- Normalized energy history `S/X`, including both ideal-prefix integrals. -/
noncomputable def normalizedEnergyHistory (c : Parameters) (y η : ℝ) : ℝ :=
  η ^ 2 * averagedDropSquare c y - (1 / 2) * averagedEnergy c y η

theorem normalizedEnergyHistory_hasDerivAt_eta c y η :
    HasDerivAt (normalizedEnergyHistory c y)
      (2 * η * averagedDropSquare c y + shapeGradient η * averagedEnergy c y η) η := by
  convert! (((hasDerivAt_id η).pow 2).mul_const (averagedDropSquare c y)).sub
    ((averagedEnergy_hasDerivAt_eta c y η).const_mul (1 / 2)) using 1
  simp [id_eq]
  ring

/-- This is precisely the axial integrated-history formula (9); the linear
mass-history contribution `D(M-η Mη)/X` vanishes for `U=k(y)η`. -/
theorem axialLag_integrated_history v y η :
    axialLag v y η = -transportW v.core v.h y η * (dropCoefficient v.core.m y * η) +
      4 * v.h * η * normalizedEnergyHistory v.core y η -
        d η * deriv (normalizedEnergyHistory v.core y) η +
          4 * A v.h * η * entrancePressure v y η -
            d η * deriv (entrancePressure v y) η := by
  rw [(normalizedEnergyHistory_hasDerivAt_eta v.core y η).deriv,
    (entrancePressure_hasDerivAt_eta v y η).deriv]
  unfold axialLag geometricAxialLag pressureAxialLag normalizedEnergyHistory
  ring

theorem entrancePressure_eq_future v {y} (hy : 0 ≤ y)
    (hyend : y ≤ v.core.endpoint) : entrancePressure v y = FuturePressureBounds.Pi v y := by
  funext η
  exact (FuturePressureBounds.Pi_eq_radial_history v hy hyend η).symm

theorem pressureGradient_eq_future v {y} (hy : 0 ≤ y)
    (hyend : y ≤ v.core.endpoint) : pressureGradient v y = deriv (FuturePressureBounds.Pi v y) := by
  funext η
  rw [← entrancePressure_eq_future v hy hyend]
  exact (entrancePressure_hasDerivAt_eta v y η).deriv.symm

noncomputable def pressureBound : ℝ := 10 * FuturePressureBounds.envelopeConstant

theorem pressureBound_pos : 0 < pressureBound :=
  mul_pos (by norm_num) FuturePressureBounds.envelopeConstant_pos

theorem actual_pressure_bounds v {y η} (hy : 0 ≤ y)
    (hyend : y ≤ v.core.endpoint) (hη : |η| ≤ 1) :
    |entrancePressure v y η| ≤ pressureBound * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 ∧
    |pressureGradient v y η| ≤ pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 ∧
    |deriv (pressureGradient v y) η| ≤ pressureBound * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  rw [entrancePressure_eq_future v hy hyend, pressureGradient_eq_future v hy hyend]
  have hb := FuturePressureBounds.uniform_pressure_bounds v hy hη
  rw [finalAngular_before v η hyend] at hb
  have hC := FuturePressureBounds.envelopeConstant_pos
  unfold pressureBound
  refine ⟨hb.1.trans ?_, hb.2.1.trans ?_, hb.2.2⟩ <;> gcongr <;> linarith

theorem geometricAxialLag_bound c {h y η} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hη : |η| ≤ 1) :
    |geometricAxialLag c h y η| ≤ 64 * |η| := by
  have hk := dropCoefficient_bounds c.m y
  have hK := averagedDropSquare_bounds c hy
  have hW : |transportW c h y η| ≤ 3 := by
    exact abs_le.2 (transportW_bounds c hh hh1 hy hη |>.imp_right (fun h => h.trans (by norm_num)))
  have hsq := parameter_square_le_one hη
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> linarith [sq_nonneg η]
  have hc : |4 * h * η ^ 2 - 2 * d η| ≤ 3 := by
    apply abs_le.2
    have hm := mul_le_mul_of_nonneg_left hsq hh
    constructor <;> linarith [mul_nonneg hh (sq_nonneg η)]
  have hB : |-(transportW c h y η) * dropCoefficient c.m y * η| ≤ 12 * |η| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hk.1]
    have hm := mul_le_mul hW hk.2 hk.1 (by norm_num : (0 : ℝ) ≤ 3)
    linarith [mul_le_mul_of_nonneg_right hm (abs_nonneg η)]
  have hA : |(4 * h * η ^ 3 - 2 * d η * η) * averagedDropSquare c y| ≤ 48 * |η| := by
    have he : 4 * h * η ^ 3 - 2 * d η * η = (4 * h * η ^ 2 - 2 * d η) * η := by ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg hK.1]
    calc
      _ ≤ (3 * |η|) * 16 := mul_le_mul
        (mul_le_mul_of_nonneg_right hc (abs_nonneg η)) hK.2 hK.1 (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by
    change _ ≤ 64 * |η|
    linarith [abs_nonneg η])

theorem pressure_coefficient_bound {h η} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100)
    (hη : |η| ≤ 1) : |2 * h * η + d η * shapeGradient η| ≤ 3 * |η| := by
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> linarith [parameter_square_le_one hη, sq_nonneg η]
  calc
    _ ≤ |2 * h * η| + |d η * shapeGradient η| := abs_add_le _ _
    _ = 2 * h * |η| + d η * |shapeGradient η| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hh, abs_of_nonneg hd.1]
    _ ≤ 2 * h * |η| + 2 * |η| := by
      apply add_le_add_right
      simpa [one_mul] using
        mul_le_mul hd.2 (abs_shapeGradient_le η) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ _ := by linarith [abs_nonneg η, mul_le_mul_of_nonneg_right hh1 (abs_nonneg η)]

theorem pressureAxialLag_bound v {y η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hy' : y ≤ v.core.dropLength + 1) (hη : |η| ≤ 1) :
    |pressureAxialLag v y η| ≤ (3 * (y + 1) + 4 * pressureBound) * |η| *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  have hC : y ≤ v.core.endpoint := by
    have h0 := v.core.pulseStart_ge_hold
    have h1 := v.core.pulseLength_pos
    dsimp [Parameters.endpoint, Parameters.holdStart] at *
    linarith
  have hp := actual_pressure_bounds v hy hC hη
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> linarith [parameter_square_le_one hη, sq_nonneg η]
  have hA : 0 ≤ 4 * A v.h ∧ 4 * A v.h ≤ 3 := by
    unfold A
    constructor <;> linarith [v.h_pos]
  have hE : 0 ≤ averagedEnergy v.core y η :=
    mul_nonneg (sq_nonneg _) (averagedClockEnergy_nonneg v.core hy)
  have hEb : averagedEnergy v.core y η ≤ (y + 1) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := (averagedEnergy_upper v.core hy hy' η).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hB := pressure_coefficient_bound v.h_pos.le hh1 hη
  unfold pressureAxialLag
  calc
    _ ≤ |-(2 * v.h * η + d η * shapeGradient η) * averagedEnergy v.core y η| +
        |4 * A v.h * η * entrancePressure v y η| + |d η * pressureGradient v y η| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |2 * v.h * η + d η * shapeGradient η| * averagedEnergy v.core y η +
        (4 * A v.h * |η|) * |entrancePressure v y η| + d η * |pressureGradient v y η| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hE, abs_of_nonneg hd.1]
      rw [← abs_mul 4 (A v.h), abs_of_nonneg hA.1]
    _ ≤ (3 * |η|) * ((y + 1) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) +
        (3 * |η|) * (pressureBound * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) +
        pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
      apply add_le_add
      · exact add_le_add (mul_le_mul hB hEb hE (by positivity))
                (mul_le_mul (mul_le_mul_of_nonneg_right hA.2 (abs_nonneg η)) hp.1
                  (abs_nonneg _) (by positivity))
      · simpa only [one_mul] using
                mul_le_mul hd.2 hp.2.1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by ring

noncomputable def axialBound : ℝ := 259 + 4 * pressureBound

theorem axialBound_pos : 0 < axialBound := by unfold axialBound; linarith [pressureBound_pos]

/-- The actual full axial lag has the required normalized drop bound. The
geometric part is suppressed by choosing the fixed prefix amplitude first. -/
theorem axialLag_drop_bound v {y η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hy' : y ≤ v.core.dropLength + 1) (hη : |η| ≤ 1)
    (hP : exp (v.core.dropLength + 1) ≤ v.core.P ^ 2) :
    |axialLag v y η| ≤ axialBound * |η| * (1 + y) *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  have hEp : (1 / 4 : ℝ) ≤ angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    have hP' : exp y ≤ v.core.P ^ 2 := (exp_le_exp.2 hy').trans hP
    have he : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
    have hA := mul_le_mul_of_nonneg_right hP' (exp_pos (-y)).le
    rw [he] at hA
    have hB := angular_square_lower v.core hy hy' hη
    linarith
  have hg := geometricAxialLag_bound v.core v.h_pos.le hh1 hy hη
  have hp := pressureAxialLag_bound v hh1 hy hy' hη
  have hg' : |geometricAxialLag v.core v.h y η| ≤
      256 * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    apply hg.trans
    linarith [mul_le_mul_of_nonneg_left hEp (show 0 ≤ 256 * |η| by positivity)]
  unfold axialLag
  apply (abs_add_le _ _).trans
  apply (add_le_add hg' hp).trans
  unfold axialBound
  have hC : 0 ≤ (256 + 4 * pressureBound) * |η| * y *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    have := pressureBound_pos
    positivity
  linarith

/-! ## The two small shear quantities in the cone test -/

noncomputable def shear (c : Parameters) (y η : ℝ) : ℝ :=
  2 * deriv (dropCoefficient c.m) y * η / angular c.P c.dropLength c.lam (y, η)

noncomputable def directionRatio (v : TailData) (y η : ℝ) : ℝ :=
  axialLag v y η /
    (angular v.core.P v.core.dropLength v.core.lam (y, η) * angularLag v.core v.h η y)

noncomputable def radialA (c : Parameters) (y : ℝ) : ℝ :=
  2 - 2 * slope c.dropLength c.lam y

theorem shear_is_actual c amp {y}
    (hy : y < c.pulseStart) η :
    shear c y η = 2 * deriv (fun t => axial c amp (t, η)) y /
      angular c.P c.dropLength c.lam (y, η) := by
  have heq : (fun t => axial c amp (t, η)) =ᶠ[𝓝 y] (dropCoefficient c.m · * η) := by
    filter_upwards [Iio_mem_nhds hy] with t ht
    exact axial_before_pulse c amp η ht.le
  rw [heq.deriv_eq,
    ((((dropCoefficient_contDiff c.m_pos).differentiable (by simp) y).hasDerivAt).mul_const η).deriv]
  unfold shear
  ring

theorem angular_square_ge_quarter (c : Parameters) {y η} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) (hη : |η| ≤ 1)
    (hP : exp (c.dropLength + 1) ≤ c.P ^ 2) :
    (1 / 4 : ℝ) ≤ angular c.P c.dropLength c.lam (y, η) ^ 2 := by
  have he : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  have hm := mul_le_mul_of_nonneg_right ((exp_le_exp.2 hy').trans hP : exp y ≤ c.P ^ 2) (exp_pos (-y)).le
  rw [he] at hm
  have hA := angular_square_lower c hy hy' hη
  linarith

theorem shear_drop_abs c {y η} (hy : 1 ≤ y)
    (hy' : y ≤ c.dropLength + 1) (hη : |η| ≤ 1)
    (hP : exp (c.dropLength + 1) ≤ c.P ^ 2) :
    |shear c y η| ≤ 4 * dropSpeed c.m := by
  have hy0 : 0 < y := by linarith
  have hd := dropCoefficient_deriv_bound c.m_pos hy0
  have he := angular_pos c.P_pos c.dropLength c.lam (y, η)
  have he2 := angular_square_ge_quarter c hy0.le hy' hη hP
  have hA : (1 / 2 : ℝ) ≤ angular c.P c.dropLength c.lam (y, η) := by
    nlinarith
  have hd' : |deriv (dropCoefficient c.m) y| ≤ dropSpeed c.m :=
    hd.trans (div_le_self (dropSpeed_pos c.m_pos).le hy)
  unfold shear
  rw [abs_div, abs_mul, abs_mul, abs_of_pos he]
  norm_num
  apply (div_le_iff₀ he).2
  have hB := mul_le_mul hd' hη (abs_nonneg η) (dropSpeed_pos c.m_pos).le
  have hC := mul_le_mul_of_nonneg_left hA
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (dropSpeed_pos c.m_pos).le)
  linarith

theorem shear_drop_square c {y η} (hy : 1 ≤ y)
    (hy' : y ≤ c.dropLength + 1) (hη : |η| ≤ 1)
    (hP : exp (c.dropLength + 1) ≤ c.P ^ 2) :
    shear c y η ^ 2 ≤ 16 * dropSpeed c.m ^ 2 := by
  have hb := shear_drop_abs c hy hy' hη hP
  have hd := dropSpeed_pos c.m_pos
  nlinarith [sq_abs (shear c y η), abs_nonneg (shear c y η)]

theorem shear_direction_identity v y η
    (hQ : 0 < angularLag v.core v.h η y) :
    |shear v.core y η * directionRatio v y η| =
      (2 * |deriv (dropCoefficient v.core.m) y| * |η| * |axialLag v y η|) /
        (angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 * angularLag v.core v.h η y) := by
  have hE := angular_pos v.core.P_pos v.core.dropLength v.core.lam (y, η)
  simp [shear, directionRatio, abs_mul, abs_div, abs_of_pos hE, abs_of_pos hQ]
  norm_num
  simp [div_eq_mul_inv, mul_inv_rev, pow_two]
  ring

theorem shear_direction_drop_bound v {y η}
    (hh1 : v.h ≤ 1 / 100) (hy : 1 ≤ y) (hy' : y ≤ v.core.dropLength + 1)
    (hη : |η| ≤ 1) (hP : exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8) :
    |shear v.core y η * directionRatio v y η| ≤
      (4 * axialBound / coneFloor) * dropSpeed v.core.m := by
  have hy0 : 0 < y := by linarith
  have hyT : y ≤ v.core.holdStart := by dsimp [Parameters.holdStart]; linarith
  have hE := angular_pos v.core.P_pos v.core.dropLength v.core.lam (y, η)
  have hQ := angularLag_pos v.core v.h_pos.le hh1 hy0.le hyT hη hhT
  have hQb := angularLag_lower v.core v.h_pos.le hh1 hy0.le hyT hη hhT
  have hQη : coneFloor * η ^ 2 ≤ angularLag v.core v.h η y := by
    linarith [mul_pos coneFloor_pos (exp_pos (-y))]
  have hd := dropCoefficient_deriv_bound v.core.m_pos hy0
  have hdy : |deriv (dropCoefficient v.core.m) y| * (1 + y) ≤ 2 * dropSpeed v.core.m := by
    have hB := (le_div_iff₀ hy0).1 hd
    have h1 : |deriv (dropCoefficient v.core.m) y| ≤
        |deriv (dropCoefficient v.core.m) y| * y :=
      le_mul_of_one_le_right (abs_nonneg _) hy
    linarith
  have hN := axialLag_drop_bound v hh1 hy0.le hy' hη hP
  rw [shear_direction_identity v y η hQ]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hE) hQ)).2
  have hA : 2 * |deriv (dropCoefficient v.core.m) y| * |η| * |axialLag v y η| ≤
      4 * axialBound * dropSpeed v.core.m * η ^ 2 *
        angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    calc
      _ ≤ 2 * |deriv (dropCoefficient v.core.m) y| * |η| *
          (axialBound * |η| * (1 + y) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (2 * axialBound * η ^ 2 * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) *
          (|deriv (dropCoefficient v.core.m) y| * (1 + y)) := by rw [← sq_abs η]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hdy
          (show 0 ≤ 2 * axialBound * η ^ 2 * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 by
            have := axialBound_pos
            positivity)
        convert! h using 1
        ring
  apply hA.trans
  have hc : 0 ≤ (4 * axialBound / coneFloor) * dropSpeed v.core.m *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    have := axialBound_pos
    have := coneFloor_pos
    have := dropSpeed_pos v.core.m_pos
    positivity
  have h := mul_le_mul_of_nonneg_left hQη hc
  convert! h using 1 <;> field_simp [coneFloor_pos.ne']

theorem radialA_drop c {y} (hy : 1 ≤ y)
    (hy' : y ≤ c.dropLength + 1) : radialA c y = 2 := by
  simp [radialA, slope_drop hy hy']

/-- Quantified strict margins in the preliminary drop cone. -/
theorem drop_cone_margins v {y η}
    (hh1 : v.h ≤ 1 / 100) (hy : 1 ≤ y) (hy' : y ≤ v.core.dropLength + 1)
    (hη : |η| ≤ 1) (hP : exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8)
    (he : dropSpeed v.core.m ≤ min (1 / 8) (coneFloor / (16 * axialBound))) :
    (7 / 4 : ℝ) ≤ radialA v.core y - shear v.core y η * directionRatio v y η ∧
      2 * shear v.core y η * directionRatio v y η + shear v.core y η ^ 2 / radialA v.core y +
        (radialA v.core y - 2) * directionRatio v y η ^ 2 ≤ 5 / 8 := by
  have he1 := he.trans (min_le_left _ _)
  have he2 := he.trans (min_le_right _ _)
  have hsw := shear_direction_drop_bound v hh1 hy hy' hη hP hhT
  have hsq := shear_drop_square v.core hy hy' hη hP
  have hS : shear v.core y η * directionRatio v y η ≤ 1 / 4 := by
    have hc : (4 * axialBound / coneFloor) * dropSpeed v.core.m ≤ 1 / 4 := by
      have hA := (le_div_iff₀ (mul_pos (by norm_num) axialBound_pos)).1 he2
      calc
        _ = 4 * axialBound * dropSpeed v.core.m / coneFloor := by ring
        _ ≤ 1 / 4 := (div_le_iff₀ coneFloor_pos).2 (by linarith)
    exact (le_abs_self _).trans (hsw.trans hc)
  have hB : shear v.core y η ^ 2 ≤ 1 / 4 := by
    have he0 := (dropSpeed_pos v.core.m_pos).le
    nlinarith
  rw [radialA_drop v.core hy hy']
  constructor <;> linarith

theorem linearLag_pos_after {r b} (hr : Continuous r) (hb : Continuous b)
    {q₀ a y} (hay : a ≤ y) (ha : 0 < linearLag r b q₀ a)
    (hs : ∀ t ∈ Icc a y, 0 ≤ b t) : 0 < linearLag r b q₀ y := by
  let F := fun t => exp (primitive r t) * b t
  have hF : Continuous F := (continuous_exp.comp (primitive_continuous_of_continuous hr)).mul hb
  have hA : 0 < q₀ + primitive F a := (mul_pos_iff_of_pos_left (exp_pos (-primitive r a))).1 ha
  have hi : 0 ≤ ∫ t in a..y, F t := intervalIntegral.integral_nonneg hay
    (fun t ht => mul_nonneg (exp_pos _).le (hs t ht))
  have hC := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable 0 a) (hF.intervalIntegrable a y)
  have hB : 0 < q₀ + primitive F y := by
    unfold primitive at hA ⊢
    linarith
  exact mul_pos (exp_pos _) hB

theorem angularSource_hold_lower (v : TailData) {y η}
    (hh1 : v.h ≤ 1 / 100) (hy : v.core.holdStart ≤ y) (hη : |η| ≤ 1) :
    v.core.lam / 2 - v.h ≤ angularSource v.core v.h η y := by
  have hy' : v.core.dropLength + 2 ≤ y := hy
  have hk : dropCoefficient v.core.m y = 0 :=
    dropCoefficient_late v.core.m_pos (by
      dsimp [Parameters.dropLength] at hy'
      linarith)
  have hl := slope_hold (lam := v.core.lam) v.core.dropLength_pos.le hy'
  have hW := transportW_second_ramp v.core (y := y) v.h_pos.le hh1 (by linarith) hη
  have hD : 0 ≤ D v.h := by unfold D; linarith [v.h_pos]
  rw [angularSource, hl, hk]
  simp [mul_zero, add_zero, neg_neg]
  linarith [mul_le_mul_of_nonneg_left hW v.core.lam_pos.le, mul_nonneg hD ((sq_nonneg η).trans (eta_shapeGradient_bounds hη).1 : 0 ≤ η * shapeGradient η)]

/-- Positive incoming angular lag at every point of the unedited shaped hold. -/
theorem angularLag_pos_on_hold (v : TailData) {y η}
    (hh1 : v.h ≤ 1 / 100) (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8)
    (hy : v.core.holdStart ≤ y) (hη : |η| ≤ 1) :
    0 < angularLag v.core v.h η y := by
  have hA := angularLag_pos v.core v.h_pos.le hh1 v.core.holdStart_pos.le le_rfl hη hhT
  apply linearLag_pos_after (angularRate_contDiff v.core).continuous
    (angularSource_contDiff v.core v.h η).continuous hy hA
  intro t ht
  have hB := angularSource_hold_lower v hh1 ht.1 hη
  linarith [v.h_small]

theorem angularLag_pos_at_pulseStart (v : TailData) {η}
    (hh1 : v.h ≤ 1 / 100) (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8)
    (hη : |η| ≤ 1) : 0 < angularLag v.core v.h η v.core.pulseStart :=
  angularLag_pos_on_hold v hh1 hhT v.core.pulseStart_ge_hold hη

/-! ## A parameter-uniform bound at the shaped-wait entrance -/

theorem shape_interval {η} (hη : |η| ≤ 1) : (1 / 2 : ℝ) ≤ shape η ∧ shape η ≤ 1 := by
  have hs := parameter_square_le_one hη
  unfold shape
  rw [← one_div]
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 1 + η ^ 2)).2
    linarith
  · exact div_le_self (by norm_num) (by linarith [sq_nonneg η])

noncomputable def entranceTime (m : ℝ) : ℝ := exp m + 12

theorem holdStart_eq_entranceTime (c : Parameters) : c.holdStart = entranceTime c.m := by
  unfold Parameters.holdStart Parameters.dropLength entranceTime
  ring

noncomputable def energyEnvelope (P T : ℝ) : ℝ := P ^ 2 * exp (2 * T)

theorem clockEnergy_le_envelope c {y T} (hy : 0 ≤ y) (hyT : y ≤ T) :
    clockEnergy c y ≤ energyEnvelope c.P T := by
  have hb := (OutgoingPulseBounds.radialAmplitude_bounds c hy).2
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.2 hyT) c.P_pos.le
  have ha : 0 ≤ radialAmplitude c.P c.dropLength c.lam y :=
    (mul_pos c.P_pos (exp_pos _)).le
  have hsq := pow_le_pow_left₀ ha (hb.trans he) 2
  simpa [clockEnergy, energyEnvelope, mul_pow, ← exp_nat_mul, Nat.cast_ofNat] using hsq

theorem angular_square_le_envelope (c : Parameters) {y T η} (hy : 0 ≤ y)
    (hyT : y ≤ T) (hη : |η| ≤ 1) :
    angular c.P c.dropLength c.lam (y, η) ^ 2 ≤ energyEnvelope c.P T := by
  have hs := shape_interval hη
  have hb := clockEnergy_le_envelope c hy hyT
  have h := mul_le_mul hb (by nlinarith [shape_pos η] : shape η ^ 2 ≤ 1) (sq_nonneg _) (by unfold energyEnvelope; positivity)
  simpa [angular, clockEnergy, mul_pow, mul_one] using h

theorem averagedEnergy_le_envelope c {y T η} (hy : 0 ≤ y)
    (hyT : y ≤ T) (hη : |η| ≤ 1) : averagedEnergy c y η ≤ energyEnvelope c.P T := by
  have hT : 0 ≤ T := hy.trans hyT
  have hK : 0 ≤ energyEnvelope c.P T := by unfold energyEnvelope; positivity
  have hA : (5 / 6 : ℝ) * c.P ^ 2 ≤ energyEnvelope c.P T := by
    unfold energyEnvelope
    linarith [sq_nonneg c.P, mul_le_mul_of_nonneg_left (one_le_exp_iff.2 (by linarith) : 1 ≤ exp (2 * T)) (sq_nonneg c.P)]
  have hb := historyAverage_le (clockEnergy_contDiff c).continuous hA hy
    (fun t ht => clockEnergy_le_envelope c ht.1 (ht.2.trans hyT))
  have hs := shape_interval hη
  have hp := mul_le_mul (by nlinarith [shape_pos η] : shape η ^ 2 ≤ 1) hb (averagedClockEnergy_nonneg c hy) (by norm_num : (0 : ℝ) ≤ 1)
  unfold averagedEnergy
  simp [one_mul] at hp
  exact hp

theorem angular_lower_envelope (c : Parameters) {y T η} (hy : 0 ≤ y)
    (hyT : y ≤ T) (hη : |η| ≤ 1) :
    c.P * exp (-T) / 2 ≤ angular c.P c.dropLength c.lam (y, η) := by
  have hb := (OutgoingPulseBounds.radialAmplitude_bounds c hy).1
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg hyT)) c.P_pos.le
  have hp := mul_le_mul (he.trans hb) (shape_interval hη).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ((mul_pos c.P_pos (Real.exp_pos _)).le)
  simpa [angular, div_eq_mul_inv, one_div, mul_one, one_mul] using hp

theorem pressureAxialLag_le_envelope v {y T η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ T) (hyend : y ≤ v.core.endpoint) (hη : |η| ≤ 1) :
    |pressureAxialLag v y η| ≤ (3 + 4 * pressureBound) * |η| * energyEnvelope v.core.P T := by
  have hp := actual_pressure_bounds v hy hyend hη
  have hEE := angular_square_le_envelope v.core hy hyT hη
  have hB := averagedEnergy_le_envelope v.core hy hyT hη
  have hB0 : 0 ≤ averagedEnergy v.core y η :=
    mul_nonneg (sq_nonneg _) (averagedClockEnergy_nonneg v.core hy)
  have hK : 0 ≤ energyEnvelope v.core.P T := by unfold energyEnvelope; positivity
  have hC := pressureBound_pos.le
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> linarith [parameter_square_le_one hη, sq_nonneg η]
  have hA : 0 ≤ 4 * A v.h ∧ 4 * A v.h ≤ 3 := by
    unfold A
    constructor <;> linarith [v.h_pos]
  have hD := pressure_coefficient_bound v.h_pos.le hh1 hη
  have hp' := hp.1.trans (mul_le_mul_of_nonneg_left hEE hC)
  have hg' := hp.2.1.trans (mul_le_mul_of_nonneg_left hEE (mul_nonneg hC (abs_nonneg η)))
  unfold pressureAxialLag
  calc
    _ ≤ |-(2 * v.h * η + d η * shapeGradient η) * averagedEnergy v.core y η| +
        |4 * A v.h * η * entrancePressure v y η| + |d η * pressureGradient v y η| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |2 * v.h * η + d η * shapeGradient η| * averagedEnergy v.core y η +
        (4 * A v.h * |η|) * |entrancePressure v y η| + d η * |pressureGradient v y η| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hB0, abs_of_nonneg hd.1]
      rw [← abs_mul 4 (A v.h), abs_of_nonneg hA.1]
    _ ≤ (3 * |η|) * energyEnvelope v.core.P T +
        (3 * |η|) * (pressureBound * energyEnvelope v.core.P T) +
        pressureBound * |η| * energyEnvelope v.core.P T := by
      apply add_le_add
      · exact add_le_add (mul_le_mul hD hB hB0 (by positivity))
                (mul_le_mul (mul_le_mul_of_nonneg_right hA.2 (abs_nonneg η)) hp'
                  (abs_nonneg _) (by positivity))
      · simpa only [one_mul] using mul_le_mul hd.2 hg' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by ring

theorem axialLag_le_envelope v {y T η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ T) (hyend : y ≤ v.core.endpoint) (hη : |η| ≤ 1) :
    |axialLag v y η| ≤ 64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P T := by
  have hg := geometricAxialLag_bound v.core v.h_pos.le hh1 hy hη
  have hp := pressureAxialLag_le_envelope v hh1 hy hyT hyend hη
  have hK : 0 ≤ (3 + 4 * pressureBound) * energyEnvelope v.core.P T := by
    have := pressureBound_pos
    unfold energyEnvelope
    positivity
  unfold axialLag
  apply (abs_add_le _ _).trans
  have hA := add_le_add hg hp
  have hg1 := mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 64)
  have hp1 := mul_le_mul_of_nonneg_left hη hK
  linarith

noncomputable def entranceRatioBound (P m : ℝ) : ℝ :=
  (64 + (3 + 4 * pressureBound) * energyEnvelope P (entranceTime m)) /
    ((P * exp (-entranceTime m) / 2) * (coneFloor * exp (-entranceTime m)))

/-- A fixed pre-`λ` bound on the ratio throughout the first ramp, drop, and
shaped-wait entrance. It depends only on the already fixed `P,m`. -/
theorem directionRatio_entrance_bound v {y η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8) :
    |directionRatio v y η| ≤ entranceRatioBound v.core.P v.core.m := by
  have hB : y ≤ v.core.endpoint := by
    have h0 := v.core.pulseStart_ge_hold
    have h1 := v.core.pulseLength_pos
    dsimp [Parameters.endpoint]
    linarith
  have hN := axialLag_le_envelope v hh1 hy hyT hB hη
  have hE := angular_lower_envelope v.core hy hyT hη
  have hQ := angularLag_lower v.core v.h_pos.le hh1 hy hyT hη hhT
  have hQ' : coneFloor * exp (-v.core.holdStart) ≤ angularLag v.core v.h η y := by
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg hyT)) coneFloor_pos.le
    linarith [mul_nonneg coneFloor_pos.le (sq_nonneg η)]
  have hA := mul_le_mul hE hQ' (mul_pos coneFloor_pos (exp_pos _)).le
    (angular_pos v.core.P_pos v.core.dropLength v.core.lam (y, η)).le
  have hlo : 0 < (v.core.P * exp (-v.core.holdStart) / 2) *
      (coneFloor * exp (-v.core.holdStart)) := by
    have := v.core.P_pos
    have := coneFloor_pos
    positivity
  have hD : 0 < angular v.core.P v.core.dropLength v.core.lam (y, η) * angularLag v.core v.h η y :=
    hlo.trans_le hA
  have hC : 0 ≤ 64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart := by
    have := pressureBound_pos
    unfold energyEnvelope
    positivity
  unfold directionRatio
  rw [abs_div, abs_of_pos hD]
  calc
    _ ≤ (64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart) /
        (angular v.core.P v.core.dropLength v.core.lam (y, η) * angularLag v.core v.h η y) :=
      div_le_div_of_nonneg_right hN hD.le
    _ ≤ (64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart) /
        ((v.core.P * exp (-v.core.holdStart) / 2) * (coneFloor * exp (-v.core.holdStart))) :=
      div_le_div_of_nonneg_left hC hlo hA
    _ = _ := by rw [holdStart_eq_entranceTime]; rfl

/-! ## Identification with the canonical, incoming-history fields -/

theorem linearLag_eq_of_solution {r b f} (hr : Continuous r)
    (hb : Continuous b) {q₀ y} (hf₀ : f 0 = q₀)
    (hf : ∀ t ∈ uIcc (0 : ℝ) y, HasDerivAt f (b t - r t * f t) t) :
    f y = linearLag r b q₀ y := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) y,
      HasDerivAt (fun t => exp (primitive r t) * f t)
        (exp (primitive r t) * b t) t := by
    intro t ht
    convert! ((primitive_hasDerivAt hr t).exp.mul (hf t ht)) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_exp.comp (primitive_continuous_of_continuous hr)).mul hb).intervalIntegrable 0 y)
  simp [primitive, intervalIntegral.integral_same, exp_zero,
    one_mul, hf₀] at hi
  change (∫ t in (0 : ℝ)..y, exp (primitive r t) * b t) =
    exp (primitive r y) * f y - q₀ at hi
  unfold linearLag
  have he : exp (-primitive r y) *
      exp (primitive r y) = 1 := by rw [← exp_add]; simp
  change f y = exp (-primitive r y) *
    (q₀ + ∫ t in (0 : ℝ)..y, exp (primitive r t) * b t)
  rw [hi]
  calc
    f y = (exp (-primitive r y) *
      exp (primitive r y)) * f y := by rw [he, one_mul]
    _ = _ := by ring

theorem canonical_Ubar_before v Amp {y}
    (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.Ubar v Amp (y, η) = averagedDrop v.core y * η := by
  exact (fun c amp η
      {y : ℝ} (hy : y ≤ c.pulseStart) ↦ show massMoment c amp η y / exp y = averagedDrop c y * η by
      have hi : (∫ t in (0 : ℝ)..y, exp t * axial c amp (t, η)) =
          (∫ t in (0 : ℝ)..y, exp t * dropCoefficient c.m t) * η := by
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp
        rw [axial_before_pulse c amp η (ht.2.trans (max_le c.pulseStart_pos.le hy))]
        ring
      rw [massMoment, hi, averagedDrop, historyAverage_formula, exp_neg]
      ring) v.core Amp η hy

theorem canonical_Ubar_parameter_before v {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y} (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.dEta (OutgoingHistories.Ubar v Amp) (y, η) = averagedDrop v.core y := by simp_all [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.Ubar_smooth v ha), canonical_Ubar_before, OutgoingHistories.dEta_eq_deriv, OutgoingHistories.Ubar_smooth]

theorem canonical_W_before v {Amp} (ha : ContDiff ℝ ∞ Amp)
    {y} (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.W v Amp (y, η) = transportW v.core v.h y η := by
  rw [OutgoingHistories.W_formula v ha, canonical_Ubar_before v Amp hy,
    canonical_Ubar_parameter_before v ha hy]
  simp [transportW, L, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor]
  ring

theorem canonical_E_parameter_ratio {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {y} (hy : y ≤ v.core.endpoint) η :
    OutgoingHistories.dEta (OutgoingHistories.E w) (y, η) /
      OutgoingHistories.E w (y, η) = -shapeGradient η := by
  have he : (fun η => OutgoingHistories.E w (y, η)) =
      fun η => radialAmplitude v.core.P v.core.dropLength v.core.lam y * shape η :=
    funext (OutgoingHistories.E_before w · hy)
  have hd := (shape_hasDerivAt η).const_mul
    (radialAmplitude v.core.P v.core.dropLength v.core.lam y)
  have he' : OutgoingHistories.dEta (OutgoingHistories.E w) (y, η) =
      -shapeGradient η * OutgoingHistories.E w (y, η) := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.E_smooth w), he, hd.deriv,
      OutgoingHistories.E_before w η hy]
    simp [angular]
    ring
  rw [he', mul_div_cancel_right₀ _ (OutgoingHistories.E_pos w (y, η)).ne']

theorem canonical_H_radial_ratio {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {y} (hy : y < v.core.endpoint) η :
    OutgoingHistories.dY (OutgoingHistories.H w) (y, η) /
      OutgoingHistories.H w (y, η) = slope v.core.dropLength v.core.lam y := by
  have he : (fun t => OutgoingHistories.H w (t, η)) =ᶠ[𝓝 y]
      (fun t => exp (t / 2) * (radialAmplitude v.core.P v.core.dropLength v.core.lam t * shape η)) := by
    filter_upwards [Iio_mem_nhds hy] with t ht
    simp [OutgoingHistories.H, OutgoingHistories.E_before w η ht.le, angular]
  have hd := (((hasDerivAt_id y).div_const 2).exp).mul
    ((radialAmplitude_hasDerivAt v.core.P v.core.dropLength v.core.lam y).mul_const (shape η))
  have hd' := hd.congr_of_eventuallyEq he
  have hx := (OutgoingHistories.dY_hasDerivAt (OutgoingHistories.H_smooth w) (y, η)).unique hd'
  have hp : OutgoingHistories.dY (OutgoingHistories.H w) (y, η) =
      slope v.core.dropLength v.core.lam y * OutgoingHistories.H w (y, η) := by
    rw [hx, OutgoingHistories.H, OutgoingHistories.E_before w η hy.le]
    simp [angular, id_eq]
    ring
  rw [hp, mul_div_cancel_right₀ _ (OutgoingHistories.H_pos w (y, η)).ne']

theorem canonical_Sq_before {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y} (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.Sq w Amp (y, η) = angularSource v.core v.h η y := by
  have hA : y < v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
  rw [OutgoingHistories.Sq_formula, canonical_W_before v ha hy,
    canonical_H_radial_ratio w hA, OutgoingHistories.U_before_pulse v Amp η hy,
    canonical_E_parameter_ratio w hA.le]
  simp [angularSource, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor, D, d]
  ring

/-- The positive scalar lag is exactly the canonical integrated angular stress.
No positivity or cone assumption is used in this identification. -/
theorem canonical_Qs_before {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y} (hy : 0 ≤ y) (hy' : y ≤ v.core.pulseStart) η :
    OutgoingHistories.Qs w Amp (y, η) = angularLag v.core v.h η y := by
  unfold angularLag
  apply linearLag_eq_of_solution (f := fun t => OutgoingHistories.Qs w Amp (t, η))
    (angularRate_contDiff v.core).continuous (angularSource_contDiff v.core v.h η).continuous
  · rw [OutgoingHistories.Qs_initial w ha]
    simp [idealAngularLag, idealAngularSource, L, D, d, shapeGradient,
      StressAlgebra.axialExponent, StressAlgebra.coordinateFactor]
  · intro t ht
    have ht' : t ≤ v.core.pulseStart := ((uIcc_of_le hy ▸ ht).2).trans hy'
    have hA : t < v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
    have hd := OutgoingHistories.Qs_hasDerivAt w ha (t, η)
    rw [canonical_Sq_before w ha ht', canonical_H_radial_ratio w hA] at hd
    exact hd

theorem canonical_Qs_pos_at_pulseStart {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) (hh1 : v.h ≤ 1 / 100)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8)
    {η} (hη : |η| ≤ 1) :
    0 < OutgoingHistories.Qs w Amp (v.core.pulseStart, η) := by
  rw [canonical_Qs_before w ha v.core.pulseStart_pos.le le_rfl]
  exact angularLag_pos_at_pulseStart v hh1 hhT hη

theorem canonical_Pi_before {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {y}
    (hy : y ≤ v.core.endpoint) η :
    OutgoingHistories.Pi w (y, η) = entrancePressure v y η := by
  have hi : (∫ t in (0 : ℝ)..y, OutgoingHistories.pressureWeight w (t, η)) =
      (shape η ^ 2 / 2) * ∫ t in (0 : ℝ)..y, clockEnergy v.core t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ v.core.endpoint :=
      ht.2.trans (max_le (SchedulePressure.endpoint_pos v).le hy)
    simp [OutgoingHistories.pressureWeight, OutgoingHistories.E_before w η ht',
      angular, clockEnergy]
    ring
  change OutgoingHistories.initialPi v η +
    (∫ t in (0 : ℝ)..y, OutgoingHistories.pressureWeight w (t, η)) = _
  rw [hi]
  unfold OutgoingHistories.initialPi entrancePressure pressureClock primitive
  ring

theorem canonical_S_before {v} {K}
    (w : UniformAngularReset.ResetWitness v K) Amp {y}
    (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.S w Amp (y, η) / exp y = normalizedEnergyHistory v.core y η := by
  have hk : IntervalIntegrable (fun t => exp t * dropCoefficient v.core.m t ^ 2) volume 0 y :=
    (continuous_exp.fun_mul ((dropCoefficient_contDiff v.core.m_pos).continuous.pow 2)).intervalIntegrable 0 y
  have he : IntervalIntegrable (fun t => exp t * clockEnergy v.core t) volume 0 y :=
    (continuous_exp.fun_mul (clockEnergy_contDiff v.core).continuous).intervalIntegrable 0 y
  change (OutgoingHistories.initialS v η +
    (∫ t in (0 : ℝ)..y, OutgoingHistories.energyWeight w Amp (t, η))) / exp y = _
  rw [(show (∫ t in (0 : ℝ)..y, OutgoingHistories.energyWeight w Amp (t, η)) =
      η ^ 2 * (∫ t in (0 : ℝ)..y, exp t * dropCoefficient v.core.m t ^ 2) -
        (shape η ^ 2 / 2) * ∫ t in (0 : ℝ)..y, exp t * clockEnergy v.core t by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hk.const_mul _) (he.const_mul _)]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ≤ v.core.pulseStart :=
        ht.2.trans (max_le v.core.pulseStart_pos.le hy)
      have hA : t ≤ v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
      simp [OutgoingHistories.energyWeight, OutgoingHistories.energyDensity,
        OutgoingHistories.X, OutgoingHistories.U_before_pulse v Amp η ht',
        OutgoingHistories.E_before w η hA, angular, clockEnergy]
      ring)]
  unfold normalizedEnergyHistory averagedDropSquare averagedEnergy averagedClockEnergy
  rw [historyAverage_formula, historyAverage_formula]
  unfold OutgoingHistories.initialS
  rw [exp_neg]
  ring

theorem canonical_M_before v Amp {y}
    (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.M v Amp (y, η) = exp y * (averagedDrop v.core y * η) := by
  have he := canonical_Ubar_before v Amp hy η
  change OutgoingHistories.M v Amp (y, η) / exp y = _ at he
  exact (div_eq_iff (exp_pos y).ne').1 he |>.trans (by ring)

theorem canonical_Ns_before {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y} (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.Ns w Amp (y, η) = axialLag v y η := by
  have hA : y ≤ v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
  have hM : (fun η => OutgoingHistories.M v Amp (y, η)) =
      fun η => exp y * (averagedDrop v.core y * η) :=
    funext (canonical_M_before v Amp hy)
  have hMd : OutgoingHistories.dEta (OutgoingHistories.M v Amp) (y, η) =
      exp y * averagedDrop v.core y := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.M_smooth v ha), hM]
    simp
  have hS : (fun η => OutgoingHistories.S w Amp (y, η)) =
      fun η => exp y * normalizedEnergyHistory v.core y η := by
    funext η
    have hs := (div_eq_iff (exp_pos y).ne').1 (canonical_S_before w Amp hy η)
    exact hs.trans (by ring)
  have hSd : OutgoingHistories.dEta (OutgoingHistories.S w Amp) (y, η) =
      exp y * deriv (normalizedEnergyHistory v.core y) η := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.S_smooth w ha), hS,
      ((normalizedEnergyHistory_hasDerivAt_eta v.core y η).const_mul (exp y)).deriv,
      (normalizedEnergyHistory_hasDerivAt_eta v.core y η).deriv]
  have hP : (fun η => OutgoingHistories.Pi w (y, η)) = entrancePressure v y :=
    funext (canonical_Pi_before w hA)
  have hPd : OutgoingHistories.dEta (OutgoingHistories.Pi w) (y, η) =
      deriv (entrancePressure v y) η := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.Pi_smooth w), hP]
  rw [OutgoingHistories.Ns_integrated, canonical_W_before v ha hy,
    OutgoingHistories.U_before_pulse v Amp η hy, canonical_M_before v Amp hy,
    hMd, congrFun hS η, hSd, canonical_Pi_before w hA, hPd,
    axialLag_integrated_history]
  simp [OutgoingHistories.X, StressAlgebra.axialExponent,
    StressAlgebra.coordinateFactor, StressAlgebra.velocityExponent, d, A]
  field_simp [(exp_pos y).ne'] ; ring

/-! ## The first and last preliminary ramps -/

theorem dropCoefficient_deriv_early {m y} (hm : 0 < m) (hy : y ≤ 1) :
    deriv (dropCoefficient m) y = 0 := by
  have he : EqOn (deriv (dropCoefficient m)) (fun _ => 0) (Iio 1) := by
    intro t ht
    have hf : dropCoefficient m =ᶠ[𝓝 t] (fun _ => 4) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact dropCoefficient_early m hx.le
    exact ((hasDerivAt_const t (4 : ℝ)).congr_of_eventuallyEq hf).deriv
  have hc := he.closure ((dropCoefficient_contDiff hm).continuous_deriv (by simp)) continuous_const
  exact hc (by rw [closure_Iio]; exact hy)

theorem dropCoefficient_deriv_late {m y} (hm : 0 < m) (hy : exp m < y) :
    deriv (dropCoefficient m) y = 0 := by
  have hf : dropCoefficient m =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact dropCoefficient_late hm ht.le
  exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hf).deriv

theorem shear_early c {y} (hy : y ≤ 1) η : shear c y η = 0 := by
  simp [shear, dropCoefficient_deriv_early c.m_pos hy, mul_zero, zero_mul, zero_div]

theorem shear_second_ramp c {y} (hy : c.dropLength + 1 ≤ y) η :
    shear c y η = 0 := by
  have he : exp c.m < y := by dsimp [Parameters.dropLength] at hy; linarith
  simp [shear, dropCoefficient_deriv_late c.m_pos he, mul_zero, zero_mul, zero_div]

theorem radialA_bounds c y : (4 / 5 : ℝ) ≤ radialA c y ∧ radialA c y ≤ 11 / 5 := by
  have hb := angularRate_bounds c y
  unfold angularRate at hb
  unfold radialA
  constructor <;> linarith

theorem radialA_upper_lam c {y} (hy : 1 ≤ y) :
    radialA c y ≤ 2 + 2 * c.lam := by
  unfold radialA
  rw [(by simp [OutgoingSchedule.slope, sigma_one hy] : slope c.dropLength c.lam y = -c.lam * sigma (y - (c.dropLength + 1)))]
  nlinarith [sigma_le_one (y - (c.dropLength + 1)), c.lam_pos]

theorem first_ramp_cone_margins v {y} (hy : y ≤ 1) η :
    (4 / 5 : ℝ) ≤ radialA v.core y - shear v.core y η * directionRatio v y η ∧
      2 * shear v.core y η * directionRatio v y η + shear v.core y η ^ 2 / radialA v.core y +
        (radialA v.core y - 2) * directionRatio v y η ^ 2 ≤ 0 := by
  have ha : radialA v.core y ≤ 2 := by
    have hs := slope_nonneg_before_dropEnd v.core (hy.trans (by linarith [v.core.dropLength_pos]))
    unfold radialA
    linarith
  rw [shear_early v.core hy]
  simp [zero_mul, mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_add, add_zero]
  refine ⟨(radialA_bounds v.core y).1, ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ha) (sq_nonneg _)

theorem second_ramp_cone_margins v {y η} (hh1 : v.h ≤ 1 / 100)
    (hy : v.core.dropLength + 1 ≤ y) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8)
    (hlam : v.core.lam * entranceRatioBound v.core.P v.core.m ^ 2 ≤ 1 / 4) :
    (2 : ℝ) ≤ radialA v.core y - shear v.core y η * directionRatio v y η ∧
      2 * shear v.core y η * directionRatio v y η + shear v.core y η ^ 2 / radialA v.core y +
        (radialA v.core y - 2) * directionRatio v y η ^ 2 ≤ 1 / 2 := by
  have hy1 : 1 ≤ y := by linarith [v.core.dropLength_pos]
  have hs := slope_nonpos_after_first_ramp v.core hy1
  have ha : 2 ≤ radialA v.core y := by unfold radialA; linarith
  have ha' := radialA_upper_lam v.core hy1
  have hw := directionRatio_entrance_bound v hh1 (by linarith) hyT hη hhT
  rw [shear_second_ramp v.core hy]
  simp [zero_mul, mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_add, add_zero]
  refine ⟨ha, ?_⟩
  have hA := mul_le_mul (show radialA v.core y - 2 ≤ 2 * v.core.lam by linarith)
    (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2 : directionRatio v y η ^ 2 ≤ entranceRatioBound v.core.P v.core.m ^ 2) (sq_nonneg _) (by linarith [v.core.lam_pos])
  linarith

/-! ## Uniform pressure-source estimates -/

noncomputable def pressureSourceBound : ℝ := 10 * pressureBound + 10

theorem pressureSourceBound_pos : 0 < pressureSourceBound := by
  unfold pressureSourceBound
  linarith [pressureBound_pos]

theorem pressureAxialSource_bound v {y η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyend : y ≤ v.core.endpoint) (hη : |η| ≤ 1) :
    |pressureAxialSource v y η| ≤ pressureSourceBound * |η| *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  have hp := actual_pressure_bounds v hy hyend hη
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> linarith [sq_nonneg η, parameter_square_le_one hη]
  have hA : 0 ≤ 4 * A v.h ∧ 4 * A v.h ≤ 3 := by
    unfold A
    constructor <;> linarith [v.h_pos]
  have hD : |-d η * pressureGradient v y η| ≤
      pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hd.1]
    simpa [one_mul] using mul_le_mul hd.2 hp.2.1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hC : |4 * A v.h * η * entrancePressure v y η| ≤
      3 * pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hA.1]
    have hb := mul_le_mul (mul_le_mul_of_nonneg_right hA.2 (abs_nonneg η)) hp.1
      (abs_nonneg _) (by positivity : 0 ≤ 3 * |η|)
    linarith
  have hB : |η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2| =
      |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    simp [abs_mul, abs_pow, sq_abs]
  unfold pressureAxialSource
  have hs : |-d η * pressureGradient v y η + 4 * A v.h * η * entrancePressure v y η +
      η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2| ≤
      |-d η * pressureGradient v y η| + |4 * A v.h * η * entrancePressure v y η| +
        |η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [hB] at hs
  unfold pressureSourceBound
  have hn := mul_nonneg (abs_nonneg η) (sq_nonneg (angular v.core.P v.core.dropLength v.core.lam (y, η)))
  linarith [mul_nonneg pressureBound_pos.le hn]

/-! ## A single ordered choice of the preliminary parameters -/

noncomputable def dropThreshold : ℝ := min (1 / 8) (coneFloor / (16 * axialBound))
noncomputable def amplitudeThreshold (m : ℝ) : ℝ := exp (exp m + 11) + 1
noncomputable def lambdaThreshold (P m : ℝ) : ℝ :=
  min (1 / 20) (1 / (4 * (entranceRatioBound P m ^ 2 + 1)))
noncomputable def heightThreshold (m lam : ℝ) : ℝ :=
  min (1 / 100) (min (lam / 4) (exp (-(entranceTime m + 3 / 5)) / 8))

theorem dropThreshold_pos : 0 < dropThreshold := lt_min (by norm_num) (div_pos coneFloor_pos (mul_pos (by norm_num) axialBound_pos))
theorem amplitudeThreshold_pos m : 0 < amplitudeThreshold m := by
  unfold amplitudeThreshold
  positivity
theorem lambdaThreshold_pos P m : 0 < lambdaThreshold P m := by
  unfold lambdaThreshold
  positivity
theorem heightThreshold_pos m {lam} (hlam : 0 < lam) : 0 < heightThreshold m lam := by
  unfold heightThreshold
  positivity

theorem preliminary_cone_margins v {y η}
    (hh1 : v.h ≤ 1 / 100) (_hy : 0 ≤ y) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hP : exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8)
    (he : dropSpeed v.core.m ≤ dropThreshold)
    (hlam : v.core.lam * entranceRatioBound v.core.P v.core.m ^ 2 ≤ 1 / 4) :
    (4 / 5 : ℝ) ≤ radialA v.core y - shear v.core y η * directionRatio v y η ∧
      2 * shear v.core y η * directionRatio v y η + shear v.core y η ^ 2 / radialA v.core y +
        (radialA v.core y - 2) * directionRatio v y η ^ 2 ≤ 5 / 8 := by
  by_cases hB : y ≤ 1
  · grind [first_ramp_cone_margins]
  by_cases hA : y ≤ v.core.dropLength + 1
  · have hm := drop_cone_margins v hh1 (le_of_not_ge hB) hA hη hP hhT he
    exact ⟨(by norm_num : (4 / 5 : ℝ) ≤ 7 / 4).trans hm.1, hm.2⟩
  · have hm := second_ramp_cone_margins v hh1 (le_of_not_ge hA) hyT hη hhT hlam
    exact ⟨(by norm_num : (4 / 5 : ℝ) ≤ 2).trans hm.1, hm.2.trans (by norm_num)⟩

theorem chosen_parameters_bounds (v : TailData)
    (hP : amplitudeThreshold v.core.m ≤ v.core.P)
    (hlam : v.core.lam ≤ lambdaThreshold v.core.P v.core.m)
    (hh : v.h ≤ heightThreshold v.core.m v.core.lam) :
    exp (v.core.dropLength + 1) ≤ v.core.P ^ 2 ∧
      v.core.lam * entranceRatioBound v.core.P v.core.m ^ 2 ≤ 1 / 4 ∧
      v.h ≤ 1 / 100 ∧ v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8 := by
  have hp : exp (exp v.core.m + 11) + 1 ≤ v.core.P := hP
  have hp' : exp (v.core.dropLength + 1) ≤ v.core.P ^ 2 := by
    have he := exp_pos (exp v.core.m + 11)
    have hA : v.core.dropLength + 1 = exp v.core.m + 11 := by
      simp [Parameters.dropLength]
      ring
    rw [hA]
    nlinarith
  have hl' := (le_div_iff₀ (show 0 < 4 * (entranceRatioBound v.core.P v.core.m ^ 2 + 1) by positivity)).1 (hlam.trans (min_le_right _ _) : v.core.lam ≤ 1 / (4 * (entranceRatioBound v.core.P v.core.m ^ 2 + 1)))
  refine ⟨hp', (by linarith [v.core.lam_pos]), hh.trans (min_le_left _ _), ?_⟩
  rw [holdStart_eq_entranceTime]
  exact hh.trans ((min_le_right _ _).trans (min_le_right _ _))

/-! ## The actual stress-cone fields and finite amplitude -/

noncomputable def coneA {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (p : ℝ × ℝ) : ℝ :=
  2 - 2 * (OutgoingHistories.dY (OutgoingHistories.H w) p / OutgoingHistories.H w p)

noncomputable def coneB {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (Amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * OutgoingHistories.dY (OutgoingHistories.U v Amp) p / OutgoingHistories.E w p

noncomputable def coneRatio {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (Amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  OutgoingHistories.Ns w Amp p / (OutgoingHistories.E w p * OutgoingHistories.Qs w Amp p)

noncomputable def preliminaryWindow (v : TailData) : Set (ℝ × ℝ) :=
  Icc 0 v.core.holdStart ×ˢ Icc (-1) 1

theorem coneA_before {v} {K} (w : UniformAngularReset.ResetWitness v K)
    {y} (hy : y < v.core.endpoint) η : coneA w (y, η) = radialA v.core y := by
  unfold coneA radialA
  rw [canonical_H_radial_ratio w hy]

theorem coneB_before {v} {K} (w : UniformAngularReset.ResetWitness v K)
    {Amp} (ha : ContDiff ℝ ∞ Amp) {y} (hy : y < v.core.pulseStart) η :
    coneB w Amp (y, η) = shear v.core y η := by
  have hA : y ≤ v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
  rw [coneB, OutgoingHistories.dY_eq_deriv (OutgoingHistories.U_smooth v ha),
    OutgoingHistories.E_before w η hA]
  exact (shear_is_actual v.core Amp hy η).symm

theorem coneRatio_before {v} {K} (w : UniformAngularReset.ResetWitness v K)
    {Amp} (ha : ContDiff ℝ ∞ Amp) {y} (hy : 0 ≤ y)
    (hy' : y ≤ v.core.pulseStart) η :
    coneRatio w Amp (y, η) = directionRatio v y η := by
  have hA : y ≤ v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
  rw [coneRatio, canonical_Ns_before w ha hy', canonical_Qs_before w ha hy hy',
    OutgoingHistories.E_before w η hA]
  rfl

theorem canonical_Qs_lower {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8) :
    coneFloor * (η ^ 2 + exp (-y)) ≤ OutgoingHistories.Qs w Amp (y, η) := by
  rw [canonical_Qs_before w ha hy (hyT.trans v.core.pulseStart_ge_hold)]
  exact angularLag_lower v.core v.h_pos.le hh1 hy hyT hη hhT

theorem canonical_Qs_pos {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y η} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8) :
    0 < OutgoingHistories.Qs w Amp (y, η) :=
  (mul_pos coneFloor_pos (add_pos_of_nonneg_of_pos (sq_nonneg η) (exp_pos _))).trans_le
    (canonical_Qs_lower w ha hh1 hy hyT hη hhT)

theorem coneA_continuous {v} {K} (w : UniformAngularReset.ResetWitness v K) :
    Continuous (coneA w) := continuous_const.sub (continuous_const.mul
    ((OutgoingHistories.dY_smooth (OutgoingHistories.H_smooth w)).continuous.div
      (OutgoingHistories.H_smooth w).continuous (fun p => (OutgoingHistories.H_pos w p).ne')))

theorem coneB_continuous {v} {K} (w : UniformAngularReset.ResetWitness v K)
    {Amp} (ha : ContDiff ℝ ∞ Amp) : Continuous (coneB w Amp) := (continuous_const.mul (OutgoingHistories.dY_smooth (OutgoingHistories.U_smooth v ha)).continuous).div
    (OutgoingHistories.E_smooth w).continuous (fun p => (OutgoingHistories.E_pos w p).ne')

theorem actual_preliminary_margins {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) (hh1 : v.h ≤ 1 / 100)
    (hP : exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ exp (-(v.core.holdStart + 3 / 5)) / 8)
    (he : dropSpeed v.core.m ≤ dropThreshold)
    (hlam : v.core.lam * entranceRatioBound v.core.P v.core.m ^ 2 ≤ 1 / 4)
    {p} (hp : p ∈ preliminaryWindow v) :
    (4 / 5 : ℝ) ≤ coneA w p - coneB w Amp p * coneRatio w Amp p ∧
      2 * coneB w Amp p * coneRatio w Amp p + coneB w Amp p ^ 2 / coneA w p +
        (coneA w p - 2) * coneRatio w Amp p ^ 2 ≤ 5 / 8 := by
  rcases p with ⟨y, η⟩
  rcases hp with ⟨hy, hη⟩
  have hyp : y < v.core.pulseStart := by grind [Parameters.pulseStart, v.core.wait_gt]
  have hye : y < v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
  rw [coneA_before w hye, coneB_before w ha hyp, coneRatio_before w ha hy.1 hyp.le]
  exact preliminary_cone_margins v hh1 hy.1 hy.2 (abs_le.2 hη) hP hhT he hlam

/-- The same canonical identification is valid to the left of clock zero. -/
theorem canonical_Qs_before_all {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y} (hy : y ≤ v.core.pulseStart) η :
    OutgoingHistories.Qs w Amp (y, η) = angularLag v.core v.h η y := by
  unfold angularLag
  apply linearLag_eq_of_solution (f := fun t => OutgoingHistories.Qs w Amp (t, η))
    (angularRate_contDiff v.core).continuous (angularSource_contDiff v.core v.h η).continuous
  · rw [OutgoingHistories.Qs_initial w ha]
    simp [idealAngularLag, idealAngularSource, L, D, d, shapeGradient,
      StressAlgebra.axialExponent, StressAlgebra.coordinateFactor]
  · intro t ht
    have ht' : t ≤ v.core.pulseStart := ht.2.trans (max_le v.core.pulseStart_pos.le hy)
    have hA : t < v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
    have hd := OutgoingHistories.Qs_hasDerivAt w ha (t, η)
    rw [canonical_Sq_before w ha ht', canonical_H_radial_ratio w hA] at hd
    exact hd

theorem canonical_Qs_ideal {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y} (hy : y ≤ 0) η :
    OutgoingHistories.Qs w Amp (y, η) = idealAngularLag v.h η := by
  rw [canonical_Qs_before_all w ha (hy.trans v.core.pulseStart_pos.le), (fun c (h η : ℝ) {y : ℝ} (hy : y ≤ 0) ↦ show angularLag c h η y = idealAngularLag h η by
      apply (fun {r b : ℝ → ℝ} (hr : Continuous r) {q₀ y : ℝ}
          (hb : ∀ t ∈ uIcc (0 : ℝ) y, b t = r t * q₀) ↦ show linearLag r b q₀ y = q₀ by
          have hi : (∫ t in (0 : ℝ)..y, exp (primitive r t) * b t) =
              (exp (primitive r y) - 1) * q₀ := by
            calc
              _ = ∫ t in (0 : ℝ)..y, (exp (primitive r t) * r t) * q₀ := by
                apply intervalIntegral.integral_congr
                intro t ht
                dsimp
                rw [hb t ht]
                ring
              _ = _ := by rw [intervalIntegral.integral_mul_const, integral_integratingFactor_rate hr]
          unfold linearLag
          change exp (-primitive r y) *
            (q₀ + (∫ t in (0 : ℝ)..y, exp (primitive r t) * b t)) = q₀
          rw [hi]
          have he : exp (-primitive r y) * exp (primitive r y) = 1 := by
            rw [← exp_add]; simp
          calc
            _ = (exp (-primitive r y) * exp (primitive r y)) * q₀ := by ring
            _ = q₀ := by rw [he, one_mul]) (angularRate_contDiff c).continuous
      intro t ht
      have ht0 : t ≤ 0 := ht.2.trans (max_le le_rfl hy)
      rw [angularSource_ideal c h η ht0]
      simp [angularRate, slope_ideal c.dropLength_pos.le ht0, idealAngularLag]
      ring) v.core v.h η hy]

theorem canonical_Qs_ideal_lower {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) (hh1 : v.h ≤ 1 / 100) {y η} (hy : y ≤ 0) (hη : |η| ≤ 1) :
    1 ≤ OutgoingHistories.Qs w Amp (y, η) := by
  rw [canonical_Qs_ideal w ha hy]
  exact idealAngularLag_lower v.h_pos.le hh1 hη

theorem actual_ideal_cone_margins {v} {K}
    (w : UniformAngularReset.ResetWitness v K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) {y} (hy : y ≤ 0) η :
    coneA w (y, η) = 4 / 5 ∧ coneB w Amp (y, η) = 0 ∧
      0 < coneA w (y, η) - coneB w Amp (y, η) * coneRatio w Amp (y, η) ∧
      2 * coneB w Amp (y, η) * coneRatio w Amp (y, η) +
        coneB w Amp (y, η) ^ 2 / coneA w (y, η) +
          (coneA w (y, η) - 2) * coneRatio w Amp (y, η) ^ 2 ≤ 0 := by
  have hC : y < v.core.pulseStart := hy.trans_lt v.core.pulseStart_pos
  have hD : y < v.core.endpoint := by grind [Parameters.endpoint, v.core.pulseLength_pos]
  have hA : coneA w (y, η) = 4 / 5 := by
    rw [coneA_before w hD]
    norm_num [radialA, slope_ideal v.core.dropLength_pos.le hy]
  have hB : coneB w Amp (y, η) = 0 := by
    rw [coneB_before w ha hC, shear_early v.core (by linarith)]
  rw [hA, hB]
  norm_num
  linarith [sq_nonneg (coneRatio w Amp (y, η))]

/-- The radial normal coefficient agrees with the logarithmic derivative of
the true angular field `E`, rather than a declared slope proxy. -/
theorem coneA_eq_E_derivative {v} {K}
    (w : UniformAngularReset.ResetWitness v K) p :
    coneA w p = 1 - 2 * OutgoingHistories.dY (OutgoingHistories.E w) p / OutgoingHistories.E w p := by
  rcases p with ⟨y, η⟩
  have hd := (((hasDerivAt_id y).div_const 2).exp).mul
    (OutgoingHistories.dY_hasDerivAt (OutgoingHistories.E_smooth w) (y, η))
  have hh := (OutgoingHistories.dY_hasDerivAt (OutgoingHistories.H_smooth w) (y, η)).unique hd
  unfold coneA
  rw [hh]
  simp [OutgoingHistories.H, id_eq]
  field_simp [(exp_pos (y / 2)).ne', (OutgoingHistories.E_pos w (y, η)).ne'] ; ring

end NavierStokes.OutgoingEntranceCone
