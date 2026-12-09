module

public import NavierStokes.FlatPrimitive
public import NavierStokes.LocalizedMomentRepair
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
public import Std.Data.DTreeMap.Internal.Balancing
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FinCases
open Real

@[expose] public section

/-!
# Constructed outgoing profiles through the axial pulse

The clock is the global logarithmic radius, with the first ramp starting at zero.
All functions below are actual formulas.  Stage inequalities are hypotheses on
real parameters, not assumptions that suitable profiles or corrections exist.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.OutgoingSchedule
open scoped Topology ContDiff BigOperators

/-! ## The manuscript's smooth step -/

def sigma (x : ℝ) : ℝ :=
  FlatCutoff.edge 1 x / (FlatCutoff.edge 1 x + FlatCutoff.edge 1 (1 - x))

theorem sigma_denom_pos x :
    0 < FlatCutoff.edge 1 x + FlatCutoff.edge 1 (1 - x) := by grind [add_pos_of_pos_of_nonneg, FlatCutoff.edge_pos, FlatCutoff.edge_nonneg, add_pos_of_nonneg_of_pos]

theorem sigma_contDiff : ContDiff ℝ ∞ sigma :=
  (FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).div
    ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).add
      ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).comp
        (contDiff_const.sub contDiff_id)))
    (fun x => (sigma_denom_pos x).ne')

theorem sigma_zero {x} (hx : x ≤ 0) : sigma x = 0 := by
  simp [sigma, FlatCutoff.edge_of_nonpos 1 hx]

theorem sigma_one {x} (hx : 1 ≤ x) : sigma x = 1 := by
  unfold sigma
  rw [FlatCutoff.edge_of_nonpos 1 (by linarith : 1 - x ≤ 0), add_zero]
  exact div_self (FlatCutoff.edge_pos 1 (by linarith)).ne'

theorem sigma_nonneg x : 0 ≤ sigma x :=
  div_nonneg (FlatCutoff.edge_nonneg 1 x) (sigma_denom_pos x).le

theorem sigma_le_one x : sigma x ≤ 1 := by
  apply (div_le_one (sigma_denom_pos x)).2
  exact le_add_of_nonneg_right (FlatCutoff.edge_nonneg 1 _)

theorem edge_monotone : Monotone (FlatCutoff.edge 1) := by
  apply monotone_of_deriv_nonneg
    ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1) :
      ContDiff ℝ ∞ _).differentiable (by simp))
  intro x
  rw [(FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 1) x).deriv]
  by_cases hx : 0 < x
  · exact div_nonneg (mul_nonneg (by norm_num) (FlatCutoff.edge_nonneg 1 x))
      (pow_nonneg hx.le 3)
  · simp [FlatCutoff.edge_of_nonpos 1 (le_of_not_gt hx)]

theorem sigma_monotone : Monotone sigma := by
  intro x y hxy
  apply (div_le_div_iff₀ (sigma_denom_pos x) (sigma_denom_pos y)).2
  have ha := edge_monotone hxy
  have hb := edge_monotone (show 1 - y ≤ 1 - x by linarith)
  have hA := mul_le_mul ha hb (FlatCutoff.edge_nonneg 1 _) (FlatCutoff.edge_nonneg 1 _)
  linarith

/-! ## Smooth primitives and the single global slope -/

def primitive (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, g t

theorem primitive_hasDerivAt {g} (hg : Continuous g) y :
    HasDerivAt (primitive g) (g y) y :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 y)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem primitive_contDiff {g} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (primitive g) := by
  apply contDiff_infty_iff_deriv.2
  constructor
  · exact fun y => (primitive_hasDerivAt hg.continuous y).differentiableAt
  · have hd : deriv (primitive g) = g := by
      funext y
      exact (primitive_hasDerivAt hg.continuous y).deriv
    rwa [hd]

theorem primitive_increment {g} (hg : Continuous g) a b c
    (hc : ∀ t ∈ uIcc a b, g t = c) :
    primitive g b = primitive g a + (b - a) * c := by
  simpa [primitive, (show (∫ t in a..b, g t) = (b - a) * c by
      calc
        _ = ∫ _t in a..b, c := intervalIntegral.integral_congr hc
        _ = _ := by simp)] using (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b)).symm

def slope (dropLength lam y : ℝ) : ℝ :=
  (3 / 5) * (1 - sigma y) - lam * sigma (y - (dropLength + 1))

theorem slope_contDiff dropLength lam : ContDiff ℝ ∞ (slope dropLength lam) :=
  (contDiff_const.mul (contDiff_const.sub sigma_contDiff)).sub
    (contDiff_const.mul (sigma_contDiff.comp (contDiff_id.sub contDiff_const)))

theorem slope_ideal {dropLength lam y} (hd : 0 ≤ dropLength) (hy : y ≤ 0) :
    slope dropLength lam y = 3 / 5 := by grind [slope, sigma_zero hy, sigma_zero]

theorem slope_drop {dropLength lam y} (hy : 1 ≤ y) (hy' : y ≤ dropLength + 1) :
    slope dropLength lam y = 0 := by grind [slope, sigma_one hy, sigma_one, sigma_zero]

theorem slope_hold {dropLength lam y} (hd : 0 ≤ dropLength)
    (hy : dropLength + 2 ≤ y) : slope dropLength lam y = -lam := by grind [slope, sigma_one]

def logAmplitude (dropLength lam : ℝ) : ℝ → ℝ :=
  primitive (slope dropLength lam · - 1 / 2)

def radialAmplitude (P dropLength lam y : ℝ) : ℝ :=
  P * exp (logAmplitude dropLength lam y)

def shape (eta : ℝ) : ℝ := (1 + eta ^ 2)⁻¹

def angular (P dropLength lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialAmplitude P dropLength lam p.1 * shape p.2

theorem radialAmplitude_contDiff P dropLength lam :
    ContDiff ℝ ∞ (radialAmplitude P dropLength lam) := contDiff_const.mul ((primitive_contDiff ((slope_contDiff dropLength lam).sub contDiff_const) : ContDiff ℝ ∞ (logAmplitude dropLength lam))).exp

theorem shape_pos eta : 0 < shape eta := by
  unfold shape
  positivity

theorem shape_contDiff : ContDiff ℝ ∞ shape :=
  (contDiff_const.add (contDiff_id.pow 2)).inv (fun eta => by positivity)

theorem angular_contDiff P dropLength lam :
    ContDiff ℝ ∞ (angular P dropLength lam) :=
  ((radialAmplitude_contDiff P dropLength lam).comp contDiff_fst).mul
    (shape_contDiff.comp contDiff_snd)

theorem angular_pos {P} (hP : 0 < P) dropLength lam p :
    0 < angular P dropLength lam p :=
  mul_pos (mul_pos hP (exp_pos _)) (shape_pos _)

theorem radialAmplitude_hasDerivAt P dropLength lam y :
    HasDerivAt (radialAmplitude P dropLength lam)
      (radialAmplitude P dropLength lam y * (slope dropLength lam y - 1 / 2)) y := by
  unfold radialAmplitude logAmplitude
  simpa [mul_assoc] using (((primitive_hasDerivAt
      (g := fun y => slope dropLength lam y - 1 / 2)
      ((slope_contDiff dropLength lam).continuous.sub continuous_const) y).exp).const_mul P)

theorem logAmplitude_ideal {dropLength lam y} (hd : 0 ≤ dropLength) (hy : y ≤ 0) :
    logAmplitude dropLength lam y = y / 10 := by
  have h := primitive_increment
    (g := fun y => slope dropLength lam y - 1 / 2)
    ((slope_contDiff dropLength lam).continuous.sub continuous_const) 0 y (1 / 10) ?_
  · simpa [logAmplitude, primitive, div_eq_mul_inv] using h
  · intro t ht
    have ht0 : t ≤ 0 := (uIcc_of_ge hy ▸ ht).2
    rw [slope_ideal hd ht0]
    norm_num

theorem angular_ideal {dropLength lam y eta P} (hd : 0 ≤ dropLength) (hy : y ≤ 0) :
    angular P dropLength lam (y, eta) = P * shape eta * exp (y / 10) := by
  simp [angular, radialAmplitude, logAmplitude_ideal hd hy]
  ring

theorem radialAmplitude_hold {dropLength lam a y P} (hd : 0 ≤ dropLength)
    (ha : dropLength + 2 ≤ a) (hay : a ≤ y) :
    radialAmplitude P dropLength lam y =
      radialAmplitude P dropLength lam a * exp (-(1 / 2 + lam) * (y - a)) := by
  have h := primitive_increment
    (g := fun y => slope dropLength lam y - 1 / 2)
    ((slope_contDiff dropLength lam).continuous.sub continuous_const) a y (-(1 / 2 + lam)) ?_
  · rw [radialAmplitude, (show logAmplitude dropLength lam y = logAmplitude dropLength lam a + -(1 / 2 + lam) * (y - a) by simpa [logAmplitude, mul_comm (y - a)] using h), exp_add]
    simp [radialAmplitude, mul_assoc]
  · intro t ht
    have hat : a ≤ t := (uIcc_of_le hay ▸ ht).1
    rw [slope_hold hd (ha.trans hat)]
    ring

/-! ## The logarithmically slow axial drop -/

def dropCoefficient (m y : ℝ) : ℝ :=
  if y ≤ 1 then 4 else 4 * (1 - sigma (log y / m))

section

attribute [local simp] dropCoefficient

theorem dropCoefficient_early m {y} (hy : y ≤ 1) :
    dropCoefficient m y = 4 := by simp [hy]

theorem dropCoefficient_eq {m y} (hm : 0 < m) (hy : 0 < y) :
    dropCoefficient m y = 4 * (1 - sigma (log y / m)) := by
  by_cases hy1 : y ≤ 1
  · have hs := sigma_zero (div_nonpos_of_nonpos_of_nonneg (log_nonpos hy.le hy1) hm.le)
    simp [hy1, hs]
  · simp [hy1]

end

theorem dropCoefficient_contDiff {m} (hm : 0 < m) :
    ContDiff ℝ ∞ (dropCoefficient m) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y < 1
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (4 : ℝ)) y).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hy] with t ht
    exact dropCoefficient_early m ht.le
  · have hy0 : 0 < y := by linarith
    apply (contDiffAt_const.mul (contDiffAt_const.sub
        (sigma_contDiff.contDiffAt.comp y ((contDiffAt_log.2 hy0.ne').div_const m))) : ContDiffAt ℝ ∞ (fun t => 4 * (1 - sigma (log t / m))) y).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy0] with t ht
    exact dropCoefficient_eq hm ht

theorem dropCoefficient_late {m y} (hm : 0 < m) (hy : exp m ≤ y) :
    dropCoefficient m y = 0 := by
  have hy0 : 0 < y := (exp_pos m).trans_le hy
  rw [dropCoefficient_eq hm hy0, sigma_one ((le_div_iff₀ hm).2 (by simpa using ((le_log_iff_exp_le hy0).2 hy : m ≤ log y)))]
  ring

theorem dropCoefficient_bounds m y :
    0 ≤ dropCoefficient m y ∧ dropCoefficient m y ≤ 4 := by
  by_cases hy : y ≤ 1
  · simp [dropCoefficient, hy]
  · simp [dropCoefficient, ite_eq_right hy, sigma_nonneg, sigma_le_one, ite_eq_right]

def initialAxial (m : ℝ) (p : ℝ × ℝ) : ℝ := dropCoefficient m p.1 * p.2

theorem initialAxial_contDiff {m} (hm : 0 < m) :
    ContDiff ℝ ∞ (initialAxial m) :=
  ((dropCoefficient_contDiff hm).comp contDiff_fst).mul contDiff_snd

/-! ## The main pulse and fixed, separated repair intervals -/

def pulseRamp : ℝ → ℝ := primitive (fun z => sigma (50 * z))

def mainPulse (z : ℝ) : ℝ := pulseRamp z * (1 - sigma (z - 10))

theorem pulseRamp_contDiff : ContDiff ℝ ∞ pulseRamp :=
  primitive_contDiff (sigma_contDiff.comp (contDiff_const.mul contDiff_id))

theorem mainPulse_contDiff : ContDiff ℝ ∞ mainPulse :=
  pulseRamp_contDiff.mul (contDiff_const.sub
    (sigma_contDiff.comp (contDiff_id.sub contDiff_const)))

theorem pulseRamp_zero {z} (hz : z ≤ 0) : pulseRamp z = 0 := by
  unfold pulseRamp primitive
  calc
    _ = ∫ _t in (0 : ℝ)..z, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply sigma_zero
      have ht0 : t ≤ 0 := (uIcc_of_ge hz ▸ ht).2
      linarith
    _ = 0 := by simp

theorem mainPulse_zero_left {z} (hz : z ≤ 0) : mainPulse z = 0 := by
  simp [mainPulse, pulseRamp_zero hz]

theorem mainPulse_zero_right {z} (hz : 11 ≤ z) : mainPulse z = 0 := by grind [mainPulse, sigma_one]

/-- Only finite real parameters and their elementary inequalities are input. -/
structure Parameters where
  P : ℝ
  m : ℝ
  lam : ℝ
  wait : ℝ
  P_pos : 0 < P
  m_pos : 0 < m
  lam_pos : 0 < lam
  lam_lt : lam < 1 / 10
  wait_gt : 25 < wait

namespace Parameters
open scoped Topology ContDiff BigOperators

def dropLength (c : Parameters) : ℝ := exp c.m + 10
def holdStart (c : Parameters) : ℝ := c.dropLength + 2
def pulseStart (c : Parameters) : ℝ := c.holdStart + c.wait
def pulseLength (c : Parameters) : ℝ := 13 / c.lam
def endpoint (c : Parameters) : ℝ := c.pulseStart + c.pulseLength

theorem dropLength_pos (c : Parameters) : 0 < c.dropLength := by
  dsimp [dropLength]
  positivity

theorem holdStart_pos (c : Parameters) : 0 < c.holdStart := by
  dsimp [holdStart]
  linarith [c.dropLength_pos]

theorem pulseStart_ge_hold (c : Parameters) : c.holdStart ≤ c.pulseStart := by
  dsimp [pulseStart]
  linarith [c.wait_gt]

theorem pulseStart_pos (c : Parameters) : 0 < c.pulseStart :=
  c.holdStart_pos.trans_le c.pulseStart_ge_hold

theorem pulseLength_pos (c : Parameters) : 0 < c.pulseLength :=
  div_pos (by norm_num) c.lam_pos

def exponents (c : Parameters) (i : Fin 2) : ℝ :=
  if i = 0 then -(1 / 2 + c.lam) else -(1 / 2 + 2 * c.lam)

/-- The log supports lie inside `(L-3.15,L-2.85)` and `(L-1.15,L-.85)`. -/
def lower (c : Parameters) (i : Fin 2) : ℝ :=
  exp (c.pulseLength - if i = 0 then 63 / 20 else 23 / 20)

def upper (c : Parameters) (i : Fin 2) : ℝ :=
  exp (c.pulseLength - if i = 0 then 57 / 20 else 17 / 20)

theorem exponents_injective (c : Parameters) : Injective c.exponents := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [exponents] at hij ⊢ <;> linarith [c.lam_pos]

theorem lower_pos (c : Parameters) i : 0 < c.lower i := exp_pos _

theorem lower_lt_upper (c : Parameters) i : c.lower i < c.upper i := by grind [lower, upper, exp_lt_exp]

theorem intervals_separated (c : Parameters) i j (hij : i < j) :
    c.upper i ≤ c.lower j := by grind [upper, lower, exp_le_exp]

theorem one_lt_lower (c : Parameters) i : 1 < c.lower i := by
  have hL : 4 < c.pulseLength := by
    apply (lt_div_iff₀ c.lam_pos).2
    linarith [c.lam_lt]
  change 1 < exp _
  rw [← exp_zero]
  apply exp_lt_exp.2
  fin_cases i <;> norm_num <;> linarith

theorem upper_lt_end (c : Parameters) i :
    c.upper i < exp c.pulseLength := by grind [upper, exp_lt_exp]

theorem main_end_lt_lower (c : Parameters) i :
    exp (11 / c.lam) < c.lower i := by
  apply exp_lt_exp.2
  have hA := (lt_div_iff₀ c.lam_pos).2 (show (63 / 20 : ℝ) * c.lam < 2 by linarith [c.lam_lt])
  have hid : 13 / c.lam - 11 / c.lam = 2 / c.lam := by ring
  dsimp [lower, pulseLength]
  fin_cases i <;> norm_num <;> linarith

end Parameters

/-! ## Explicit smooth debts and constructed corrections -/

def prefixM (c : Parameters) : ℝ :=
  4 + ∫ y in (0 : ℝ)..c.pulseStart, exp y * dropCoefficient c.m y

def prefixJ (c : Parameters) : ℝ :=
  (5 / 2) * sqrt 2 * c.P +
    ∫ y in (0 : ℝ)..c.pulseStart,
      sqrt 2 * exp (3 * y / 2) *
        radialAmplitude c.P c.dropLength c.lam y * dropCoefficient c.m y

def pulseAmplitude (c : Parameters) : ℝ :=
  radialAmplitude c.P c.dropLength c.lam c.pulseStart

def momentScale (c : Parameters) (i : Fin 2) : ℝ :=
  if i = 0 then exp c.pulseStart * pulseAmplitude c
  else sqrt 2 * exp (3 * c.pulseStart / 2) * pulseAmplitude c ^ 2

theorem pulseAmplitude_pos c : 0 < pulseAmplitude c :=
  mul_pos c.P_pos (exp_pos _)

theorem momentScale_pos c i : 0 < momentScale c i := by
  unfold momentScale
  split_ifs
  · exact mul_pos (exp_pos _) (pulseAmplitude_pos c)
  · simp [mul_pos, sqrt_pos, exp_pos, sq_pos_of_pos, pulseAmplitude_pos]

def prefixCoefficient (c : Parameters) (i : Fin 2) : ℝ :=
  (if i = 0 then prefixM c else prefixJ c) / momentScale c i

def mainMoment (c : Parameters) (i : Fin 2) : ℝ :=
  ∫ x in (1 : ℝ)..exp c.pulseLength,
    x ^ c.exponents i * mainPulse (c.lam * log x)

def debt (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) (i : Fin 2) : ℝ :=
  -(prefixCoefficient c i * eta * (1 + eta ^ 2) + amp eta * mainMoment c i)

theorem debt_contDiff c {amp} (ha : ContDiff ℝ ∞ amp)
    i : ContDiff ℝ ∞ (debt c amp · i) :=
  ((contDiff_const.mul contDiff_id).mul (contDiff_const.add (contDiff_id.pow 2)) |>.add
    (ha.mul contDiff_const)).neg

def correction (c : Parameters) (amp : ℝ → ℝ) (eta x : ℝ) : ℝ :=
  LocalizedMomentRepair.repair c.exponents c.lower c.upper (debt c amp eta) x

theorem correction_contDiff_joint c {amp}
    (ha : ContDiff ℝ ∞ amp) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => correction c amp p.2 (exp p.1)) := by
  rw [(show (fun p => correction c amp p.2 (exp p.1)) =
      (fun p : ℝ × ℝ => ∑ i, debt c amp p.2 i *
        LocalizedMomentRepair.repair c.exponents c.lower c.upper (Pi.single i 1)
          (exp p.1)) by
      funext p
      exact congrFun (LocalizedMomentRepair.repair_eq_sum_coordinate
        c.exponents c.lower c.upper (debt c amp p.2)) (exp p.1))]
  apply ContDiff.sum
  intro i _
  exact ((debt_contDiff c ha i).comp contDiff_snd).mul
    ((LocalizedMomentRepair.repair_contDiff c.exponents c.lower c.upper (Pi.single i 1)).comp
      contDiff_fst.exp)

theorem correction_zero_of_outside c amp eta x
    (hx : ∀ i, x ∉ Ioo (c.lower i) (c.upper i)) :
    correction c amp eta x = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((LocalizedMomentRepair.repair_tsupport_subset_open
      c.exponents c.lower c.upper (debt c amp eta) c.lower_lt_upper)
      (subset_tsupport _ h))
  exact hx i hi

theorem correction_zero_early c amp eta {y}
    (hy : y ≤ 0) : correction c amp eta (exp y) = 0 := by
  apply correction_zero_of_outside
  intro i hi
  have hey : exp y ≤ 1 := by simpa using exp_le_exp.2 hy
  linarith [c.one_lt_lower i, hi.1]

theorem correction_zero_late c amp eta {y}
    (hy : c.pulseLength ≤ y) : correction c amp eta (exp y) = 0 := by
  apply correction_zero_of_outside
  intro i hi
  have hey := exp_le_exp.2 hy
  linarith [c.upper_lt_end i, hi.2]

def pulseRatio (c : Parameters) (amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  amp p.2 * mainPulse (c.lam * p.1) + correction c amp p.2 (exp p.1)

theorem pulseRatio_contDiff c {amp}
    (ha : ContDiff ℝ ∞ amp) : ContDiff ℝ ∞ (pulseRatio c amp) :=
  ((ha.comp contDiff_snd).mul
    (mainPulse_contDiff.comp (contDiff_const.mul contDiff_fst))).add
    (correction_contDiff_joint c ha)

def axial (c : Parameters) (amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  initialAxial c.m p + angular c.P c.dropLength c.lam p *
    pulseRatio c amp (p.1 - c.pulseStart, p.2)

theorem axial_contDiff c {amp}
    (ha : ContDiff ℝ ∞ amp) : ContDiff ℝ ∞ (axial c amp) :=
  (initialAxial_contDiff c.m_pos).add ((angular_contDiff c.P c.dropLength c.lam).mul
    ((pulseRatio_contDiff c ha).comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)))

theorem axial_before_pulse c amp eta {y}
    (hy : y ≤ c.pulseStart) : axial c amp (y, eta) = dropCoefficient c.m y * eta := by
  simp [axial, initialAxial, (fun {y : ℝ}
   (hy : y ≤ 0) ↦ show pulseRatio c amp (y, eta) = 0 by
      simp [pulseRatio]
      rw [mainPulse_zero_left (mul_nonpos_of_nonneg_of_nonpos c.lam_pos.le hy),
        correction_zero_early c amp eta hy]
      ring) (by linarith : y - c.pulseStart ≤ 0)]

theorem axial_shaped_wait c amp eta {y}
    (hy : c.holdStart ≤ y) (hy' : y ≤ c.pulseStart) : axial c amp (y, eta) = 0 := by
  rw [axial_before_pulse c amp eta hy', dropCoefficient_late c.m_pos]
  · ring
  · grind [Parameters.holdStart, Parameters.dropLength]

theorem axial_after_pulse c amp eta {y}
    (hy : c.endpoint ≤ y) : axial c amp (y, eta) = 0 := by
  simp [axial, initialAxial, (fun {y : ℝ}
   hy ↦ show pulseRatio c amp (y, eta) = 0 by
      have h13 : 13 ≤ c.lam * y := by
        have h := (div_le_iff₀ c.lam_pos).1 hy
        linarith
      simp [pulseRatio]
      rw [mainPulse_zero_right (by linarith : 11 ≤ c.lam * y),
        correction_zero_late c amp eta hy]
      ring) (show c.pulseLength ≤ y - c.pulseStart by
          dsimp [Parameters.endpoint] at hy
          linarith),
    dropCoefficient_late c.m_pos (show exp c.m ≤ y by
        have hB := c.pulseStart_ge_hold
        have hL := c.pulseLength_pos
        dsimp [Parameters.endpoint] at hy
        dsimp [Parameters.holdStart, Parameters.dropLength] at hB
        linarith)]

theorem angular_shaped_wait (c : Parameters) eta {y}
    (hy : c.holdStart ≤ y) :
    angular c.P c.dropLength c.lam (y, eta) =
      radialAmplitude c.P c.dropLength c.lam c.holdStart * shape eta *
        exp (-(1 / 2 + c.lam) * (y - c.holdStart)) := by
  unfold angular
  rw [radialAmplitude_hold c.dropLength_pos.le (by rfl) hy]
  ring

/-! ## Exact finite radial moments of the pulse -/

def radialPulse (c : Parameters) (amp : ℝ → ℝ) (eta x : ℝ) : ℝ :=
  amp eta * mainPulse (c.lam * log x) + correction c amp eta x

theorem radialPulse_exp c amp eta y :
    radialPulse c amp eta (exp y) = pulseRatio c amp (y, eta) := by
  simp [radialPulse, pulseRatio]

theorem radialPulse_continuousOn c amp eta :
    ContinuousOn (radialPulse c amp eta) (Ioi 0) := (continuousOn_const.mul
    (mainPulse_contDiff.continuous.comp_continuousOn (continuousOn_const.mul (continuousOn_id.log (fun _ hx => ne_of_gt hx) : ContinuousOn Real.log (Ioi (0 : ℝ)))))).add
    ((LocalizedMomentRepair.repair_contDiff c.exponents c.lower c.upper
      (debt c amp eta)).continuous.continuousOn)

theorem pulse_moment_exact c amp eta i :
    (∫ x in (1 : ℝ)..exp c.pulseLength,
      x ^ c.exponents i * radialPulse c amp eta x) =
        -(prefixCoefficient c i * eta * (1 + eta ^ 2)) := by
  have hle : 1 ≤ exp c.pulseLength := by
    simpa using exp_le_exp.2 c.pulseLength_pos.le
  have hA : ∀ x ∈ Icc (1 : ℝ) (exp c.pulseLength), x ≠ 0 := by grind
  have hB : ContinuousOn (fun x => x ^ c.exponents i)
      (Icc 1 (exp c.pulseLength)) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (hA x hx))
  calc
    _ = (∫ x in (1 : ℝ)..exp c.pulseLength,
          x ^ c.exponents i * (amp eta * mainPulse (c.lam * log x))) +
        (∫ x in (1 : ℝ)..exp c.pulseLength,
          x ^ c.exponents i * correction c amp eta x) := by
      simp [radialPulse, mul_add]
      exact intervalIntegral.integral_add (ContinuousOn.intervalIntegrable_of_Icc hle
          (hB.mul (continuousOn_const.mul
            (mainPulse_contDiff.continuous.comp_continuousOn (continuousOn_const.mul (continuousOn_id.log hA : ContinuousOn log (Icc (1 : ℝ) (exp c.pulseLength))))))) : IntervalIntegrable
      (fun x => x ^ c.exponents i * (amp eta * mainPulse (c.lam * log x)))
      volume 1 (exp c.pulseLength)) (ContinuousOn.intervalIntegrable_of_Icc hle
          (hB.mul ((LocalizedMomentRepair.repair_contDiff
            c.exponents c.lower c.upper (debt c amp eta)).continuous.continuousOn)) : IntervalIntegrable
      (fun x => x ^ c.exponents i * correction c amp eta x)
      volume 1 (exp c.pulseLength))
    _ = amp eta * mainMoment c i + debt c amp eta i := by
      rw [(fun c amp eta i ↦ show (∫ x in (1 : ℝ)..exp c.pulseLength,
        x ^ c.exponents i * correction c amp eta x) = debt c amp eta i by
          rw [intervalIntegral.integral_eq_integral_of_support_subset]
          · exact (LocalizedMomentRepair.repair_exact c.exponents c.lower c.upper (debt c amp eta)
              c.exponents_injective c.lower_pos c.lower_lt_upper c.intervals_separated i : (∫ x, x ^ c.exponents i * correction c amp eta x) = debt c amp eta i)
          · intro x hx
            obtain ⟨j, hj⟩ := mem_iUnion.1 ((LocalizedMomentRepair.repair_tsupport_subset_open
                c.exponents c.lower c.upper (debt c amp eta) c.lower_lt_upper)
                (subset_tsupport _ (show correction c amp eta x ≠ 0 by
                    intro hC
                    exact hx (by simp [hC]))))
            exact ⟨(c.one_lt_lower j).trans hj.1, hj.2.le.trans (c.upper_lt_end j).le⟩)]
      congr 1
      unfold mainMoment
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by unfold debt; ring

/-- Reattaching the actual prefix gives zero total mass and angular moments.
The two components have physical factors `shape η` and `(shape η)^2`. -/
theorem pulse_closes_prefix c amp eta :
    prefixM c * eta + momentScale c 0 * shape eta *
      (∫ x in (1 : ℝ)..exp c.pulseLength,
        x ^ c.exponents 0 * radialPulse c amp eta x) = 0 ∧
    prefixJ c * eta * shape eta + momentScale c 1 * (shape eta)^2 *
      (∫ x in (1 : ℝ)..exp c.pulseLength,
        x ^ c.exponents 1 * radialPulse c amp eta x) = 0 := by
  rw [pulse_moment_exact, pulse_moment_exact]
  have hs : 1 + eta ^ 2 ≠ 0 := by positivity
  have hM := (momentScale_pos c 0).ne'
  have hJ := (momentScale_pos c 1).ne'
  simp [prefixCoefficient, shape, Fin.isValue, reduceIte, one_ne_zero]
  constructor <;> field_simp <;> ring

/-! ## The moments of the combined log-radius profile -/

theorem exp_weight_substitution {R} (hR : ContinuousOn R (Ioi 0))
    a B L :
    (∫ y in B..B + L, exp ((a + 1) * (y - B)) * R (exp (y - B))) =
      ∫ x in (1 : ℝ)..exp L, x ^ a * R x := by
  have hA : ∀ x ∈ (fun y => exp (y - B)) '' uIcc B (B + L), 0 < x := by
    rintro x ⟨y, hy, rfl⟩
    exact exp_pos _
  calc
    _ = ∫ y in B..B + L,
        ((fun x => x ^ a * R x) ∘ (fun y => exp (y - B))) y *
          exp (y - B) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp [comp_apply, rpow_def_of_pos (exp_pos _), log_exp]
      rw [show (a + 1) * (y - B) = (y - B) * a + (y - B) by ring, exp_add]
      ring
    _ = _ := by simpa using (intervalIntegral.integral_comp_mul_deriv'
        (a := B) (b := B + L) (f := fun y => exp (y - B))
        (f' := fun y => exp (y - B)) (g := fun x => x ^ a * R x)
        (fun y _ => by simpa using ((hasDerivAt_id y).sub_const B).exp)
        ((continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn)
        ((continuousOn_id.rpow_const (fun x hx => Or.inl (hA x hx).ne') : ContinuousOn (fun x => x ^ a)
      ((fun y => exp (y - B)) '' uIcc B (B + L))).mul (hR.mono (fun x hx => hA x hx))))

theorem axial_radial_contDiff c amp eta :
    ContDiff ℝ ∞ (fun y => axial c amp (y, eta)) := ((dropCoefficient_contDiff c.m_pos).mul contDiff_const).add (((angular_contDiff c.P c.dropLength c.lam).comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ ∞ (fun y => angular c.P c.dropLength c.lam (y, eta))).mul (by
      change ContDiff ℝ ∞ (fun y => amp eta * mainPulse (c.lam * (y - c.pulseStart)) +
        LocalizedMomentRepair.repair c.exponents c.lower c.upper (debt c amp eta)
          (Real.exp (y - c.pulseStart)))
      exact (contDiff_const.mul (mainPulse_contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
        ((LocalizedMomentRepair.repair_contDiff c.exponents c.lower c.upper (debt c amp eta)).comp
          (contDiff_id.sub contDiff_const).exp) : ContDiff ℝ ∞ (fun y => pulseRatio c amp (y - c.pulseStart, eta))))

theorem angular_pulse c eta {y} (hy : c.pulseStart ≤ y) :
    angular c.P c.dropLength c.lam (y, eta) =
      pulseAmplitude c * shape eta * exp (-(1 / 2 + c.lam) * (y - c.pulseStart)) := by
  unfold angular
  rw [radialAmplitude_hold c.dropLength_pos.le c.pulseStart_ge_hold hy]
  unfold pulseAmplitude
  ring

theorem axial_pulse c amp eta {y}
    (hy : c.pulseStart ≤ y) :
    axial c amp (y, eta) = angular c.P c.dropLength c.lam (y, eta) *
      radialPulse c amp eta (exp (y - c.pulseStart)) := by grind [axial, initialAxial, radialPulse_exp, Parameters.holdStart, Parameters.dropLength, dropCoefficient_late, c.m_pos, c.pulseStart_ge_hold]

theorem mass_integrand_pulse c amp eta {y}
    (hy : c.pulseStart ≤ y) :
    exp y * axial c amp (y, eta) =
      (momentScale c 0 * shape eta) *
        (exp ((c.exponents 0 + 1) * (y - c.pulseStart)) *
          radialPulse c amp eta (exp (y - c.pulseStart))) := by
  rw [axial_pulse c amp eta hy, angular_pulse c eta hy]
  norm_num [momentScale]
  calc
    _ = (pulseAmplitude c * shape eta) *
        (exp y * exp (-(1 / 2 + c.lam) * (y - c.pulseStart))) *
          radialPulse c amp eta (exp (y - c.pulseStart)) := by ring_nf
    _ = _ := by rw [(show exp y * exp (-(1 / 2 + c.lam) * (y - c.pulseStart)) =
      exp c.pulseStart * exp ((c.exponents 0 + 1) * (y - c.pulseStart)) by
        rw [← exp_add, ← exp_add]
        congr 1
        norm_num [Parameters.exponents]
        ring)]; ring

/-- `X=e^y`; the first term is the exact mass of the ideal prefix `0<X≤1`. -/
def massMoment (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  4 * eta + ∫ t in (0 : ℝ)..y, exp t * axial c amp (t, eta)

/-- The first term integrates `U H` over the ideal prefix `0<X≤1`. -/
def angularMoment (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  (5 / 2) * sqrt 2 * c.P * eta * shape eta +
    ∫ t in (0 : ℝ)..y,
      sqrt 2 * exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
        axial c amp (t, eta)

theorem massMoment_at_pulseStart c amp eta :
    massMoment c amp eta c.pulseStart = prefixM c * eta := by
  unfold massMoment prefixM
  rw [(show (∫ t in (0 : ℝ)..c.pulseStart, exp t * axial c amp (t, eta)) =
      (∫ t in (0 : ℝ)..c.pulseStart, exp t * dropCoefficient c.m t) * eta by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp
      rw [axial_before_pulse c amp eta ((uIcc_of_le c.pulseStart_pos.le ▸ ht).2)]
      ring)]
  ring

theorem correction_zero_on_main_pulse c amp eta
    {y} (hy : y ≤ 11 / c.lam) : correction c amp eta (exp y) = 0 := by
  apply correction_zero_of_outside
  intro i hi
  have hey := exp_le_exp.2 hy
  linarith [c.main_end_lt_lower i, hi.1]

theorem axial_ideal c amp eta {y} (hy : y ≤ 0) :
    axial c amp (y, eta) = 4 * eta := by
  rw [axial_before_pulse c amp eta (hy.trans c.pulseStart_pos.le),
    dropCoefficient_early c.m (by linarith)]

/-- Both moments are the actual log-coordinate integrals of the combined fields. -/
theorem massMoment_endpoint c amp eta :
    massMoment c amp eta c.endpoint = 0 := by
  have hF : Continuous (fun t => exp t * axial c amp (t, eta)) :=
    continuous_exp.mul (axial_radial_contDiff c amp eta).continuous
  have hA := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable 0 c.pulseStart) (hF.intervalIntegrable c.pulseStart c.endpoint)
  calc
    massMoment c amp eta c.endpoint = massMoment c amp eta c.pulseStart +
        (∫ t in c.pulseStart..c.endpoint, exp t * axial c amp (t, eta)) := by
      unfold massMoment
      rw [← hA]
      ring
    _ = 0 := by
      rw [massMoment_at_pulseStart, (show (∫ t in c.pulseStart..c.endpoint, exp t * axial c amp (t, eta)) =
      (momentScale c 0 * shape eta) *
        (∫ x in (1 : ℝ)..exp c.pulseLength,
          x ^ c.exponents 0 * radialPulse c amp eta x) by
          calc
            _ = ∫ t in c.pulseStart..c.pulseStart + c.pulseLength,
                (momentScale c 0 * shape eta) *
                  (exp ((c.exponents 0 + 1) * (t - c.pulseStart)) *
                    radialPulse c amp eta (exp (t - c.pulseStart))) := by
              apply intervalIntegral.integral_congr
              intro t ht
              dsimp
              apply mass_integrand_pulse c amp eta
              exact (uIcc_of_le (show c.pulseStart ≤ c.endpoint by
                dsimp [Parameters.endpoint]; linarith [c.pulseLength_pos]) ▸ ht).1
            _ = _ := by
              rw [intervalIntegral.integral_const_mul,
                exp_weight_substitution (radialPulse_continuousOn c amp eta)])]
      exact (pulse_closes_prefix c amp eta).1

theorem angularMoment_endpoint c amp eta :
    angularMoment c amp eta c.endpoint = 0 := by
  have hF : Continuous (fun t => sqrt 2 * exp (3 * t / 2) *
      angular c.P c.dropLength c.lam (t, eta) * axial c amp (t, eta)) :=
    ((continuous_const.mul (continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const 2))).mul (((angular_contDiff c.P c.dropLength c.lam).comp (contDiff_id.prodMk contDiff_const)).continuous : Continuous (fun t => angular c.P c.dropLength c.lam (t, eta)))).mul
      (axial_radial_contDiff c amp eta).continuous
  have hI : (∫ t in c.pulseStart..c.endpoint,
      sqrt 2 * exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
        axial c amp (t, eta)) =
      (momentScale c 1 * shape eta ^ 2) *
        (∫ x in (1 : ℝ)..exp c.pulseLength,
          x ^ c.exponents 1 * radialPulse c amp eta x) := by
    calc
      _ = ∫ t in c.pulseStart..c.pulseStart + c.pulseLength,
          (momentScale c 1 * shape eta ^ 2) *
            (exp ((c.exponents 1 + 1) * (t - c.pulseStart)) *
              radialPulse c amp eta (exp (t - c.pulseStart))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp
        apply (fun c amp eta {y : ℝ}
      hy ↦ show sqrt 2 * exp (3 * y / 2) * angular c.P c.dropLength c.lam (y, eta) *
          axial c amp (y, eta) =
        (momentScale c 1 * (shape eta)^2) *
          (exp ((c.exponents 1 + 1) * (y - c.pulseStart)) *
            radialPulse c amp eta (exp (y - c.pulseStart))) by
            rw [axial_pulse c amp eta hy, angular_pulse c eta hy]
            norm_num [momentScale]
            calc
              _ = (sqrt 2 * pulseAmplitude c ^ 2 * shape eta ^ 2) *
                  (exp (3 * y / 2) * exp (-(1 / 2 + c.lam) * (y - c.pulseStart)) ^ 2) *
                    radialPulse c amp eta (exp (y - c.pulseStart)) := by ring_nf
              _ = _ := by rw [(show exp (3 * y / 2) *
                exp (-(1 / 2 + c.lam) * (y - c.pulseStart)) ^ 2 =
                exp (3 * c.pulseStart / 2) *
                  exp ((c.exponents 1 + 1) * (y - c.pulseStart)) by
                  rw [pow_two, ← exp_add, ← exp_add, ← exp_add]
                  congr 1
                  norm_num [Parameters.exponents]
                  ring)]; ring) c amp eta
        exact (uIcc_of_le (show c.pulseStart ≤ c.endpoint by
          dsimp [Parameters.endpoint]; linarith [c.pulseLength_pos]) ▸ ht).1
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          exp_weight_substitution (radialPulse_continuousOn c amp eta)]
  calc
    angularMoment c amp eta c.endpoint = angularMoment c amp eta c.pulseStart +
        (∫ t in c.pulseStart..c.endpoint,
          sqrt 2 * exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
            axial c amp (t, eta)) := by
      unfold angularMoment
      rw [← (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hF.intervalIntegrable 0 c.pulseStart) (hF.intervalIntegrable c.pulseStart c.endpoint))]
      ring
    _ = 0 := by
      rw [(fun c amp eta ↦ show angularMoment c amp eta c.pulseStart = prefixJ c * eta * shape eta by
          have hI : (∫ t in (0 : ℝ)..c.pulseStart,
              sqrt 2 * exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
                axial c amp (t, eta)) =
              (∫ t in (0 : ℝ)..c.pulseStart,
                sqrt 2 * exp (3 * t / 2) *
                  radialAmplitude c.P c.dropLength c.lam t * dropCoefficient c.m t) *
                  (eta * shape eta) := by
            rw [← intervalIntegral.integral_mul_const]
            apply intervalIntegral.integral_congr
            intro t ht
            dsimp
            rw [axial_before_pulse c amp eta ((uIcc_of_le c.pulseStart_pos.le ▸ ht).2)]
            unfold angular
            ring
          unfold angularMoment prefixJ
          rw [hI]
          ring), hI]
      exact (pulse_closes_prefix c amp eta).2

theorem massMoment_after_pulse c amp eta {y}
    (hy : c.endpoint ≤ y) : massMoment c amp eta y = 0 := by
  have hF : Continuous (fun t => exp t * axial c amp (t, eta)) :=
    continuous_exp.mul (axial_radial_contDiff c amp eta).continuous
  have hA := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable 0 c.endpoint) (hF.intervalIntegrable c.endpoint y)
  calc
    massMoment c amp eta y = massMoment c amp eta c.endpoint := by
      unfold massMoment
      rw [← hA, (show (∫ t in c.endpoint..y, exp t * axial c amp (t, eta)) = 0 by
          calc
            _ = ∫ _t in c.endpoint..y, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              dsimp
              rw [axial_after_pulse c amp eta ((uIcc_of_le hy ▸ ht).1), mul_zero]
            _ = 0 := by simp), add_zero]
    _ = 0 := massMoment_endpoint c amp eta

theorem angularMoment_after_pulse c amp eta {y}
    (hy : c.endpoint ≤ y) : angularMoment c amp eta y = 0 := by
  have hF : Continuous (fun t => sqrt 2 * exp (3 * t / 2) *
      angular c.P c.dropLength c.lam (t, eta) * axial c amp (t, eta)) :=
    ((continuous_const.mul (continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const 2))).mul (((angular_contDiff c.P c.dropLength c.lam).comp
          (contDiff_id.prodMk contDiff_const)).continuous : Continuous (fun t => angular c.P c.dropLength c.lam (t, eta)))).mul
      (axial_radial_contDiff c amp eta).continuous
  calc
    angularMoment c amp eta y = angularMoment c amp eta c.endpoint := by
      unfold angularMoment
      rw [← (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hF.intervalIntegrable 0 c.endpoint) (hF.intervalIntegrable c.endpoint y)), (show (∫ t in c.endpoint..y,
      sqrt 2 * exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
        axial c amp (t, eta)) = 0 by
          calc
            _ = ∫ _t in c.endpoint..y, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              dsimp
              rw [axial_after_pulse c amp eta ((uIcc_of_le hy ▸ ht).1), mul_zero]
            _ = 0 := by simp), add_zero]
    _ = 0 := angularMoment_endpoint c amp eta

/-- The manuscript's precise shaped-wait duration is a valid instance. -/
def paperParameters (P m lam : ℝ) (hP : 0 < P) (hm : 0 < m)
    (hlam : 0 < lam) (hlam' : lam < 1 / 10) : Parameters where
  P := P
  m := m
  lam := lam
  wait := 60 * log (1 / lam)
  P_pos := hP
  m_pos := hm
  lam_pos := hlam
  lam_lt := hlam'
  wait_gt := by
    have h := one_sub_inv_le_log_of_pos (one_div_pos.2 hlam)
    simp [one_div, inv_inv] at h ⊢
    nlinarith

end NavierStokes.OutgoingSchedule
