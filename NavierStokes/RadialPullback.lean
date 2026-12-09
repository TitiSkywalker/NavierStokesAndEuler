module

public import NavierStokes.WeightedRadialPrimitive
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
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
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Real

@[expose] public section

/-!
# Physical power-coordinate pullback of the weighted radial inverse

The power coordinate is `U = R^d` on a fixed positive annulus. Smooth positive
regularizations below the annulus make every source and output a genuine
globally defined smooth function. They agree with the prescribed power maps
where the source or the output can be nonzero.
-/

noncomputable section

namespace NavierStokes.RadialPullback

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open WeightedRadialPrimitive

theorem nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-- A globally smooth positive radius, identical to the radius above `2ℓ`. -/
noncomputable def positiveRadius (ℓ x : ℝ) : ℝ :=
  ℓ + (x - ℓ) * smoothTransition ((x - ℓ) / ℓ)

theorem positiveRadius_contDiff ℓ : ContDiff ℝ ∞ (positiveRadius ℓ) := by
  unfold positiveRadius
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ℓ)))

theorem positiveRadius_eq_left {ℓ x} (hℓ : 0 < ℓ) (hx : x ≤ ℓ) :
    positiveRadius ℓ x = ℓ := by
  simp [positiveRadius, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hℓ.le), mul_zero, add_zero]

theorem positiveRadius_eq_self {ℓ x} (hℓ : 0 < ℓ) (hx : 2 * ℓ ≤ x) :
    positiveRadius ℓ x = x := by
  simp only [positiveRadius, smoothTransition.one_of_one_le ((one_le_div hℓ).2 (by linarith) : 1 ≤ (x - ℓ) / ℓ), mul_one]
  ring

theorem positiveRadius_pos {ℓ} (hℓ : 0 < ℓ) x : 0 < positiveRadius ℓ x := by
  by_cases hx : x ≤ ℓ
  · rw [positiveRadius_eq_left hℓ hx]
    exact hℓ
  · have hA : 0 ≤ (x - ℓ) * smoothTransition ((x - ℓ) / ℓ) :=
      mul_nonneg (sub_nonneg.2 (le_of_not_ge hx)) (smoothTransition.nonneg _)
    unfold positiveRadius
    linarith

theorem positiveRadius_le_max {ℓ} (hℓ : 0 < ℓ) x :
    positiveRadius ℓ x ≤ max ℓ x := by
  by_cases hx : x ≤ ℓ
  · rw [positiveRadius_eq_left hℓ hx, max_eq_left hx]
  · have hxl : ℓ ≤ x := le_of_not_ge hx
    rw [max_eq_right hxl]
    have hm := mul_le_mul_of_nonneg_left (smoothTransition.le_one ((x - ℓ) / ℓ))
      (sub_nonneg.2 hxl)
    unfold positiveRadius
    linarith

theorem positiveRadius_lt {ℓ x t} (hℓ : 0 < ℓ) (hℓt : ℓ < t) (hxt : x < t) :
    positiveRadius ℓ x < t := by grind [positiveRadius_le_max, max_lt]

noncomputable def powerChart (d a R : ℝ) : ℝ := (positiveRadius (a / 4) R) ^ d
noncomputable def inverseChart (d a U : ℝ) : ℝ := (positiveRadius (a ^ d / 4) U) ^ d⁻¹
noncomputable def radialJacobian (d R : ℝ) : ℝ := d * R ^ (d - 1)

theorem powerChart_contDiff {a} (ha : 0 < a) d :
    ContDiff ℝ ∞ (powerChart d a) :=
  (positiveRadius_contDiff (a / 4)).rpow_const_of_ne
    (fun R => (positiveRadius_pos (by positivity) R).ne')

theorem inverseChart_contDiff {a} (ha : 0 < a) d :
    ContDiff ℝ ∞ (inverseChart d a) :=
  (positiveRadius_contDiff (a ^ d / 4)).rpow_const_of_ne
    (fun U => (positiveRadius_pos (div_pos (rpow_pos_of_pos ha d) (by norm_num)) U).ne')

theorem inverseChart_pos {a} (ha : 0 < a) d U : 0 < inverseChart d a U :=
  rpow_pos_of_pos
    (positiveRadius_pos (div_pos (rpow_pos_of_pos ha d) (by norm_num)) U) d⁻¹

theorem radialJacobian_pos {d R} (hd : 0 < d) (hR : 0 < R) :
    0 < radialJacobian d R := mul_pos hd (rpow_pos_of_pos hR _)

theorem powerChart_eq {a R} (ha : 0 < a) (hR : a / 2 ≤ R) d :
    powerChart d a R = R ^ d := by grind [powerChart, positiveRadius_eq_self]

theorem inverseChart_eq {a U} (ha : 0 < a) d (hU : a ^ d / 2 ≤ U) :
    inverseChart d a U = U ^ d⁻¹ := by grind [inverseChart, positiveRadius_eq_self, div_pos, rpow_pos_of_pos]

theorem inverseChart_power {a R d} (ha : 0 < a) (hd : 0 < d) (hR : a ≤ R) :
    inverseChart d a (R ^ d) = R := by grind [rpow_rpow_inv (ha.le.trans hR) hd.ne', rpow_pos_of_pos, rpow_le_rpow, inverseChart_eq, rpow_rpow_inv]

theorem inverseChart_rpow {a U d} (ha : 0 < a) (hd : 0 < d) (hU : a ^ d ≤ U) :
    (inverseChart d a U) ^ d = U := by
  have haU := rpow_pos_of_pos ha d
  rw [inverseChart_eq ha d (by linarith), rpow_inv_rpow (haU.le.trans hU) hd.ne']

theorem powerChart_lt_left {a R d} (ha : 0 < a) (hd : 0 < d) (hR : R < a) :
    powerChart d a R < a ^ d :=
  rpow_lt_rpow (positiveRadius_pos (by positivity) R).le
    (positiveRadius_lt (by positivity) (by linarith) hR) hd

theorem inverseChart_lt_left {a U d} (ha : 0 < a) (hd : 0 < d) (hU : U < a ^ d) :
    inverseChart d a U < a := by grind [inverseChart, rpow_rpow_inv ha.le hd.ne', rpow_pos_of_pos, rpow_rpow_inv, rpow_lt_rpow, positiveRadius_pos, positiveRadius_lt, inv_pos]

theorem powerChart_gt_right {a b R d} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (hR : b < R) : b ^ d < powerChart d a R := by grind [powerChart_eq, rpow_lt_rpow]

theorem inverseChart_gt_right {a b U d} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (hU : b ^ d < U) : b < inverseChart d a U := by grind [rpow_rpow_inv (ha.trans hab).le hd.ne', rpow_pos_of_pos, rpow_lt_rpow, inverseChart_eq, rpow_rpow_inv, inv_pos]

theorem powerChart_mem {a b R d} (ha : 0 < a) (hd : 0 < d) (hR : R ∈ Ioo a b) :
    powerChart d a R ∈ Ioo (a ^ d) (b ^ d) := by grind [powerChart_eq, rpow_lt_rpow]

theorem inverseChart_mem {a b U d} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hU : U ∈ Ioo (a ^ d) (b ^ d)) : inverseChart d a U ∈ Ioo a b := by grind [rpow_rpow_inv ha.le hd.ne', rpow_rpow_inv (ha.trans hab).le hd.ne', rpow_pos_of_pos, inverseChart_eq, rpow_lt_rpow, inv_pos, rpow_rpow_inv]

theorem powerChart_hasDerivAt {a R} (ha : 0 < a) (hR : a / 2 < R) d :
    HasDerivAt (powerChart d a) (radialJacobian d R) R := (Real.hasDerivAt_rpow_const (Or.inl (show R ≠ 0 by linarith))).congr_of_eventuallyEq (show powerChart d a =ᶠ[𝓝 R] (fun s : ℝ => s ^ d) by
      filter_upwards [Ioi_mem_nhds hR] with s hs
      exact powerChart_eq ha hs.le d)

section Sources

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def liftChart (φ : ℝ → ℝ) (z : ℝ × E) : ℝ × E := (φ z.1, z.2)

theorem liftChart_contDiff {φ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (liftChart (E := E) φ) := (hφ.comp contDiff_fst).prodMk contDiff_snd

noncomputable def sourceMultiplier (d a U : ℝ) : ℝ := (radialJacobian d (inverseChart d a U))⁻¹
noncomputable def normalizeSource (d a : ℝ) (g : ℝ × E → V) (z : ℝ × E) : V :=
  sourceMultiplier d a z.1 • g (liftChart (inverseChart d a) z)

theorem sourceMultiplier_contDiff {a d} (ha : 0 < a) (hd : 0 < d) :
    ContDiff ℝ ∞ (sourceMultiplier d a) := by
  apply ContDiff.inv
  · exact contDiff_const.mul ((inverseChart_contDiff ha d).rpow_const_of_ne
      (fun U => (inverseChart_pos ha d U).ne'))
  · exact fun U => (radialJacobian_pos hd (inverseChart_pos ha d U)).ne'

theorem normalizeSource_contDiff {a d} (ha : 0 < a) (hd : 0 < d)
    {g : ℝ × E → V} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (normalizeSource d a g) :=
  ((sourceMultiplier_contDiff ha hd).comp contDiff_fst).smul
    (hg.comp (liftChart_contDiff (inverseChart_contDiff ha d)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem normalizeSource_at_power {a R d} (ha : 0 < a) (hd : 0 < d)
    (hR : a ≤ R) (g : ℝ × E → V) Y :
    normalizeSource d a g (R ^ d, Y) = (radialJacobian d R)⁻¹ • g (R, Y) := by
  simp [normalizeSource, sourceMultiplier, liftChart, inverseChart_power ha hd hR]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem normalizeSource_supported {a b d} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {g : ℝ × E → V} (hs : RadialAlias.RadiallySupported a b g) :
    RadialAlias.RadiallySupported (a ^ d) (b ^ d) (normalizeSource d a g) := by
  intro z hz
  have hr := hs (show g (liftChart (inverseChart d a) z) ≠ 0 by
      intro h
      exact hz (by simp [normalizeSource, h]))
  constructor <;> by_contra h
  · exact (not_lt_of_ge hr.1) (inverseChart_lt_left ha hd (lt_of_not_ge h))
  · exact (not_lt_of_ge hr.2) (inverseChart_gt_right ha hab hd (lt_of_not_ge h))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem normalizeSource_eq_formula {a b d U} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (hU : 0 < U) {g : ℝ × E → V}
    (hs : RadialAlias.RadiallySupported a b g) Y :
    normalizeSource d a g (U, Y) = (radialJacobian d (U ^ d⁻¹))⁻¹ • g (U ^ d⁻¹, Y) := by
  have haU := rpow_pos_of_pos ha d
  by_cases hUa : a ^ d ≤ U
  · grind [normalizeSource, sourceMultiplier, liftChart, inverseChart_eq]
  · have hA : U < a ^ d := lt_of_not_ge hUa
    rw [TransportPrimitive.radial_zero_of_lt (normalizeSource_supported ha hab hd hs) hA,
      TransportPrimitive.radial_zero_of_lt hs (show U ^ d⁻¹ < a by
          simpa [rpow_rpow_inv ha.le hd.ne'] using (rpow_lt_rpow hU.le hA (inv_pos.2 hd))), smul_zero]

noncomputable def pullback (d a : ℝ) (F : ℝ × E → V) : ℝ × E → V :=
  F ∘ liftChart (powerChart d a)

theorem pullback_contDiff {a} (ha : 0 < a) d
    {F : ℝ × E → V} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (pullback d a F) :=
  hF.comp (liftChart_contDiff (powerChart_contDiff ha d))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem pullback_supported {a b d} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {F : ℝ × E → V} (hs : RadialAlias.RadiallySupported (a ^ d) (b ^ d) F) :
    RadialAlias.RadiallySupported a b (pullback d a F) := by
  intro z hz
  have hr := hs hz
  constructor <;> by_contra h
  · exact (not_lt_of_ge hr.1) (powerChart_lt_left ha hd (lt_of_not_ge h))
  · exact (not_lt_of_ge hr.2) (powerChart_gt_right ha hab hd (lt_of_not_ge h))

noncomputable def physicalGraphDeriv (d M : ℝ) (v : E) (F : ℝ × E → V) (z : ℝ × E) : V :=
  fderiv ℝ F z (1, (radialJacobian d z.1 * M) • v)

/-- After source normalization, the Jacobian cancels exactly, including the
auxiliary shift in the transformed coordinate. -/
theorem normalized_radial_integral {a R d} (ha : 0 < a) (hd : 0 < d) (hR : a ≤ R)
    {g : ℝ × E → V} (hg : ContDiff ℝ ∞ g) M U₀ v Y :
    (∫ U in (a ^ d)..(R ^ d), normalizeSource d a g (U, Y + (M * (U - U₀)) • v)) =
      ∫ s in a..R, g (s, Y + (M * (s ^ d - U₀)) • v) := by
  let F : ℝ → V := fun U => normalizeSource d a g (U, Y + (M * (U - U₀)) • v)
  have hF : Continuous F := (normalizeSource_contDiff ha hd hg).continuous.comp
    (continuous_id.prodMk (continuous_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)))
  rw [← (fun {a R d : ℝ} (ha : 0 < a) (hR : a ≤ R)
      F (hF : Continuous F) ↦ show (∫ s in a..R, radialJacobian d s • F (s ^ d)) =
        ∫ U in (a ^ d)..(R ^ d), F U by
      have hA (s : ℝ) (hs : s ∈ uIcc a R) : 0 < s := by
        rw [uIcc_of_le hR] at hs
        exact ha.trans_le hs.1
      exact intervalIntegral.integral_deriv_smul_comp
        (fun s hs => hasDerivAt_rpow_const (Or.inl (hA s hs).ne')) (contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne (fun s hs => (hA s hs).ne')) : ContDiffOn ℝ ∞ (radialJacobian d) (uIcc a R)).continuousOn hF) ha hR F hF]
  apply intervalIntegral.integral_congr
  intro s hs
  have has : a ≤ s := (show s ∈ Icc a R by simpa [uIcc_of_le hR] using hs).1
  dsimp [F]
  rw [normalizeSource_at_power ha hd has, smul_smul,
    mul_inv_cancel₀ (radialJacobian_pos hd (ha.trans_le has)).ne', one_smul]

noncomputable def physicalCompact (d a b M : ℝ) (v : E) (g : ℝ × E → V) : ℝ × E → V :=
  pullback d a (TransportPrimitive.compactIntegral
    (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d)) M v (normalizeSource d a g))

theorem physicalCompact_contDiff [CompleteSpace V] {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g) M v :
    ContDiff ℝ ∞ (physicalCompact d a b M v g) :=
  pullback_contDiff ha d (TransportPrimitive.compactIntegral_contDiff
    (TransportPrimitive.interiorCutoff_contDiff _ _)
    (normalizeSource_contDiff ha hd hg) (normalizeSource_supported ha hab hd hs))

theorem physicalCompact_supported {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g) M v :
    RadialAlias.RadiallySupported a b (physicalCompact d a b M v g) :=
  pullback_supported ha hab hd (TransportPrimitive.canonicalCompact_supported
    (rpow_lt_rpow ha.le hab hd) (normalizeSource_contDiff ha hd hg).continuous
    (normalizeSource_supported ha hab hd hs))

/-- The pulled-back operator is the physical shifted radial integral, with
the original source g and no uncancelled Jacobian. -/
theorem physicalCompact_eq_radialIntegral {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    M v z (hz : a ≤ z.1) :
    physicalCompact d a b M v g z =
      (∫ s in a..z.1, g (s, z.2 + (M * (s ^ d - z.1 ^ d)) • v)) -
      TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) (z.1 ^ d) •
        (∫ s in a..b, g (s, z.2 + (M * (s ^ d - z.1 ^ d)) • v)) := by
  have hF := (normalizeSource_contDiff ha hd hg).continuous
  have hS := normalizeSource_supported ha hab hd hs
  change TransportPrimitive.compactIntegral _ _ _ _ (powerChart d a z.1, z.2) = _
  rw [powerChart_eq ha (by linarith) d, TransportPrimitive.compactIntegral,
    TransportPrimitive.pastIntegral_eq_radialInterval hF hS,
    TransportPrimitive.totalIntegral_eq_radialInterval hF hS]
  simp [normalized_radial_integral ha hd hz hg, normalized_radial_integral ha hd hab.le hg]

noncomputable def physicalAlias (d a b M : ℝ) (v : E) (g : ℝ × E → V) (z : ℝ × E) : V :=
  (radialJacobian d z.1 * deriv (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d))
      (powerChart d a z.1)) •
    TransportPrimitive.totalIntegral M v (normalizeSource d a g) (liftChart (powerChart d a) z)

noncomputable def physicalCutoff (d a b R : ℝ) : ℝ :=
  TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) (powerChart d a R)

theorem physicalCutoff_contDiff {a} (ha : 0 < a) d b :
    ContDiff ℝ ∞ (physicalCutoff d a b) :=
  (TransportPrimitive.interiorCutoff_contDiff _ _).comp (powerChart_contDiff ha d)

theorem deriv_physicalCutoff {a R} (ha : 0 < a) (hR : a / 2 < R) d b :
    deriv (physicalCutoff d a b) R = radialJacobian d R *
      deriv (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d)) (powerChart d a R) := by
  unfold physicalCutoff
  simpa [Function.comp_def, mul_comm] using (((TransportPrimitive.interiorCutoff_contDiff (a ^ d) (b ^ d)).differentiable
      (by simp) (powerChart d a R)).hasDerivAt.comp R (powerChart_hasDerivAt ha hR d)).deriv

/-- Exact inverse identity in the physical radial graph coordinate, including
the compactification alias and the source normalization. -/
theorem physicalGraphDeriv_physicalCompact [CompleteSpace V] {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    M v z (hz : a ≤ z.1) :
    physicalGraphDeriv d M v (physicalCompact d a b M v g) z =
      g z - physicalAlias d a b M v g z := by
  have hnf := normalizeSource_contDiff ha hd hg
  have hns := normalizeSource_supported ha hab hd hs
  have hχ := TransportPrimitive.interiorCutoff_contDiff (a ^ d) (b ^ d)
  have hF := TransportPrimitive.compactIntegral_contDiff (M := M) (v := v) hχ hnf hns
  unfold physicalCompact
  rw [(fun {a d M : ℝ} (ha : 0 < a) v
      {F : ℝ × E → V} z hz
      (hF : DifferentiableAt ℝ F (liftChart (powerChart d a) z)) ↦ show physicalGraphDeriv d M v (pullback d a F) z = radialJacobian d z.1 •
        TransportPrimitive.fixedDeriv (1, M • v) F (liftChart (powerChart d a) z) by
      change (fderiv ℝ (F ∘ liftChart (powerChart d a)) z)
        (1, (radialJacobian d z.1 * M) • v) = _
      rw [(hF.hasFDerivAt.comp z ((fun {φ : ℝ → ℝ} {c : ℝ} (hφ : HasDerivAt φ c z.1) ↦ show HasFDerivAt (liftChart φ)
          ((c • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)) z by
             exact (hφ.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt).prodMk
               (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt) (powerChart_hasDerivAt ha hz d))).fderiv, ContinuousLinearMap.comp_apply]
      rw [(show ((radialJacobian d z.1 • ContinuousLinearMap.fst ℝ ℝ E).prod
          (ContinuousLinearMap.snd ℝ ℝ E)) (1, (radialJacobian d z.1 * M) • v) =
            radialJacobian d z.1 • (1, M • v) by ext <;> simp [smul_smul]), map_smul]
      rfl) ha v z (by linarith)
    (hF.differentiable (by simp) _), TransportPrimitive.transport_compactIntegral hχ hnf hns]
  simp [physicalAlias, liftChart, powerChart_eq ha (by linarith : a / 2 ≤ z.1) d,
    normalizeSource_at_power ha hd hz, smul_sub, smul_smul,
    mul_inv_cancel₀ (radialJacobian_pos hd (ha.trans_le hz)).ne', one_smul]

theorem physicalAlias_supported {a b d} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    M v (g : ℝ × E → V) :
    RadialAlias.RadiallySupported a b (physicalAlias d a b M v g) := by
  have hA : a ^ d < b ^ d := rpow_lt_rpow ha.le hab hd
  intro z hz
  constructor <;> by_contra h
  · exact hz (by simp [physicalAlias, ((fun {a b U : ℝ} (hab : a < b) (hU : U ≤ a) ↦ show deriv (TransportPrimitive.interiorCutoff a b) U = 0 by
            exact ((hasDerivAt_const U (0 : ℝ)).congr_of_eventuallyEq (show TransportPrimitive.interiorCutoff a b =ᶠ[𝓝 U] (fun _ => 0) by
                filter_upwards [Iio_mem_nhds (show U < (2 * a + b) / 3 by linarith)] with x hx
                exact TransportPrimitive.interiorCutoff_zero hab hx.le)).deriv) hA (powerChart_lt_left ha hd (lt_of_not_ge h)).le), mul_zero, zero_smul])
  · exact hz (by simp [physicalAlias, ((fun {a b U : ℝ} (hab : a < b) (hU : b ≤ U) ↦ show deriv (TransportPrimitive.interiorCutoff a b) U = 0 by
            exact ((hasDerivAt_const U (1 : ℝ)).congr_of_eventuallyEq (show TransportPrimitive.interiorCutoff a b =ᶠ[𝓝 U] (fun _ => 1) by
                filter_upwards [Ioi_mem_nhds (show (a + 2 * b) / 3 < U by linarith)] with x hx
                exact TransportPrimitive.interiorCutoff_one hab hx.le)).deriv) hA (powerChart_gt_right ha hab hd (lt_of_not_ge h)).le), mul_zero, zero_smul])

theorem physicalCutoff_zero_left {a b d R} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hR : R < a) : physicalCutoff d a b R = 0 := by
  have hA : a ^ d < b ^ d := rpow_lt_rpow ha.le hab hd
  have hB := powerChart_lt_left ha hd hR
  exact TransportPrimitive.interiorCutoff_zero hA (by linarith)

theorem deriv_physicalCutoff_zero_left {a b d R} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hR : R < a) : deriv (physicalCutoff d a b) R = 0 := ((hasDerivAt_const R (0 : ℝ)).congr_of_eventuallyEq (show physicalCutoff d a b =ᶠ[𝓝 R] (fun _ => 0) by
      filter_upwards [Iio_mem_nhds hR] with x hx
      exact physicalCutoff_zero_left ha hab hd hx)).deriv

theorem physicalAlias_eq_cutoff_derivative_global {a b d M}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) v (g : ℝ × E → V) z :
    physicalAlias d a b M v g z = deriv (physicalCutoff d a b) z.1 •
      TransportPrimitive.totalIntegral M v (normalizeSource d a g) (liftChart (powerChart d a) z) := by
  by_cases hz : a / 2 < z.1
  · exact (fun {a d b M : ℝ} (ha : 0 < a)
      v g z (hz : a / 2 < z.1) ↦ show physicalAlias d a b M v g z = deriv (physicalCutoff d a b) z.1 •
        TransportPrimitive.totalIntegral M v (normalizeSource d a g) (liftChart (powerChart d a) z) by
      rw [deriv_physicalCutoff ha hz]
      rfl) ha v g z hz
  · have hza : z.1 < a := by linarith
    rw [TransportPrimitive.radial_zero_of_lt (physicalAlias_supported ha hab hd M v g) hza,
      deriv_physicalCutoff_zero_left ha hab hd hza, zero_smul]

theorem physicalAlias_contDiff [CompleteSpace V] {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g) M v :
    ContDiff ℝ ∞ (physicalAlias d a b M v g) := by
  rw [(funext (physicalAlias_eq_cutoff_derivative_global ha hab hd v g) : physicalAlias d a b M v g = (fun z =>
      deriv (physicalCutoff d a b) z.1 •
        TransportPrimitive.totalIntegral M v (normalizeSource d a g) (liftChart (powerChart d a) z)))]
  exact (((contDiff_infty_iff_deriv.1 (physicalCutoff_contDiff ha d b)).2).comp contDiff_fst).smul
    ((TransportPrimitive.totalIntegral_contDiff (normalizeSource_contDiff ha hd hg)
      (normalizeSource_supported ha hab hd hs)).comp (liftChart_contDiff (powerChart_contDiff ha d)))

/-- Global physical inverse identity. Below the positive annulus, the source,
the output derivative, and the alias all vanish by their proved support. -/
theorem physicalGraphDeriv_physicalCompact_global [CompleteSpace V] {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : ℝ × E → V}
    (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    M v z :
    physicalGraphDeriv d M v (physicalCompact d a b M v g) z = g z - physicalAlias d a b M v g z := by
  by_cases hz : a ≤ z.1
  · exact physicalGraphDeriv_physicalCompact ha hab hd hg hs M v z hz
  · have hza : z.1 < a := lt_of_not_ge hz
    rw [physicalGraphDeriv, (TransportPrimitive.radial_zero_of_lt
        (TransportPrimitive.radialSupport_fderiv (physicalCompact_supported ha hab hd hg hs M v)) hza), _root_.zero_apply,
      TransportPrimitive.radial_zero_of_lt hs hza,
      TransportPrimitive.radial_zero_of_lt (physicalAlias_supported ha hab hd M v g) hza, sub_self]

end Sources

/-! ### Exact exponential weight and controlled inverse-edge powers -/

theorem logPosition_power {a R} (ha : 0 < a) (hR : 0 < R) d :
    logPosition (a ^ d) (R ^ d) = d * logPosition a R := by
  unfold logPosition
  rw [log_div (rpow_pos_of_pos hR d).ne' (rpow_pos_of_pos ha d).ne',
    log_rpow hR, log_rpow ha, log_div hR.ne' ha.ne']
  ring

theorem logLength_power {a b} (ha : 0 < a) (hb : 0 < b) d :
    logLength (a ^ d) (b ^ d) = d * logLength a b := logPosition_power ha hb d

theorem delta_scale_lower {d L x} (hd : 0 < d) (hx : x ∈ Ioo 0 L) :
    min 1 d * delta L x ≤ delta (d * L) (d * x) := by
  have hc : 0 ≤ min 1 d := le_min zero_le_one hd.le
  have hδ : 0 ≤ delta L x := (delta_pos hx).le
  change min 1 d * delta L x ≤ min 1 (min (d * x) (d * L - d * x))
  apply le_min
  · exact (mul_le_mul (min_le_left _ _) (delta_le_one L x) hδ zero_le_one).trans_eq (one_mul 1)
  · apply le_min
    · exact mul_le_mul (min_le_right _ _) (delta_le_left L x) hδ hd.le
    · have h := mul_le_mul (min_le_right (1 : ℝ) d) (delta_le_right L x) hδ hd.le
      linarith

theorem delta_scale_reverse_lower {d L x} (hd : 0 < d) (hx : x ∈ Ioo 0 L) :
    min 1 d⁻¹ * delta (d * L) (d * x) ≤ delta L x := by grind [inv_mul_cancel_left₀ hd.ne', mul_pos, mul_lt_mul_of_pos_left, inv_mul_cancel_left₀, delta_scale_lower, inv_pos]

theorem edge_scaled c {d x} (hd : 0 < d) (hx : 0 < x) :
    FlatCutoff.edge (d ^ 2 * c) (d * x) = FlatCutoff.edge c x := by
  rw [FlatCutoff.edge_of_pos _ (mul_pos hd hx), FlatCutoff.edge_of_pos _ hx]
  congr 1
  field_simp

theorem zeta_scaled cL cR {d L x} (hd : 0 < d) (hx : x ∈ Ioo 0 L) :
    zeta (d ^ 2 * cL) (d ^ 2 * cR) (d * L) (d * x) = zeta cL cR L x := by
  unfold zeta
  rw [show d * L - d * x = d * (L - x) by ring,
    edge_scaled cL hd hx.1, edge_scaled cR hd (sub_pos.2 hx.2)]

theorem weight_scale_forward cL cR {d L x} (hd : 0 < d)
    (hx : x ∈ Ioo 0 L) p :
    weight (d ^ 2 * cL) (d ^ 2 * cR) (d * L) p (d * x) ≤
      ((min 1 d) ^ p)⁻¹ * weight cL cR L p x := by
  have hc : 0 < min 1 d := lt_min zero_lt_one hd
  have hδ := delta_pos hx
  rw [weight, zeta_scaled cL cR hd hx]
  calc
    _ ≤ zeta cL cR L x / (min 1 d * delta L x) ^ p :=
      div_le_div_of_nonneg_left (zeta_pos cL cR hx).le (pow_pos (mul_pos hc hδ) p) (pow_le_pow_left₀ (mul_nonneg hc.le hδ.le) (delta_scale_lower hd hx) p)
    _ = ((min 1 d) ^ p)⁻¹ * weight cL cR L p x := by
      simp [weight, mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring

theorem weight_scale_reverse cL cR {d L x} (hd : 0 < d)
    (hx : x ∈ Ioo 0 L) p :
    weight cL cR L p x ≤ ((min 1 d⁻¹) ^ p)⁻¹ *
      weight (d ^ 2 * cL) (d ^ 2 * cR) (d * L) p (d * x) := by
  have hc : 0 < min 1 d⁻¹ := lt_min zero_lt_one (inv_pos.2 hd)
  have hδ := delta_pos (⟨mul_pos hd hx.1, mul_lt_mul_of_pos_left hx.2 hd⟩ : d * x ∈ Ioo 0 (d * L))
  rw [weight]
  calc
    _ ≤ zeta cL cR L x / (min 1 d⁻¹ * delta (d * L) (d * x)) ^ p :=
      div_le_div_of_nonneg_left (zeta_pos cL cR hx).le (pow_pos (mul_pos hc hδ) p) (pow_le_pow_left₀ (mul_nonneg hc.le hδ.le) (delta_scale_reverse_lower hd hx) p)
    _ = ((min 1 d⁻¹) ^ p)⁻¹ *
        weight (d ^ 2 * cL) (d ^ 2 * cR) (d * L) p (d * x) := by
      rw [weight, zeta_scaled cL cR hd hx]
      simp [mul_pow, div_eq_mul_inv]
      ring

/-- Scaling the exponential coefficients by d² preserves exactly the same
exponential flat weight under U=R^d; only a fixed clipped-edge factor changes. -/
theorem logWeight_power_forward {a b R d} (ha : 0 < a) (hd : 0 < d)
    (hR : R ∈ Ioo a b) cL cR p :
    logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (R ^ d) ≤
      ((min 1 d) ^ p)⁻¹ * logWeight cL cR a b p R := by
  unfold logWeight
  rw [logLength_power ha (ha.trans (hR.1.trans hR.2)) d,
    logPosition_power ha (ha.trans hR.1) d]
  exact weight_scale_forward cL cR hd (logPosition_mem ha hR) p

theorem logWeight_power_reverse {a b R d} (ha : 0 < a) (hd : 0 < d)
    (hR : R ∈ Ioo a b) cL cR p :
    logWeight cL cR a b p R ≤ ((min 1 d⁻¹) ^ p)⁻¹ *
      logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (R ^ d) := by
  unfold logWeight
  rw [logLength_power ha (ha.trans (hR.1.trans hR.2)) d,
    logPosition_power ha (ha.trans hR.1) d]
  exact weight_scale_reverse cL cR hd (logPosition_mem ha hR) p

/-! ### Uniform genuine finite jets under fixed radial maps -/

section FiniteJets

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Positive-order derivatives of a radial coordinate change are independent
of the auxiliary base point. This follows from translation identities. -/
theorem liftChart_jet_aux_independent {φ} (hφ : ContDiff ℝ ∞ φ)
    n R Y :
    iteratedFDeriv ℝ (n + 1) (liftChart φ) (R, Y) =
      iteratedFDeriv ℝ (n + 1) (liftChart φ) (R, (0 : E)) := by
  calc
    _ = iteratedFDeriv ℝ (n + 1) (fun z => liftChart φ (z + (0, Y))) (R, 0) := by
      rw [iteratedFDeriv_comp_add_right]
      simp [Prod.mk_add_mk, add_zero, zero_add]
    _ = iteratedFDeriv ℝ (n + 1) (fun z => liftChart φ z + (0, Y)) (R, 0) := by
      rw [(show (fun z => liftChart φ (z + (0, Y))) =
        (liftChart φ · + (0, Y)) by
          funext z
          simp [liftChart, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk])]
    _ = iteratedFDeriv ℝ (n + 1) (liftChart φ) (R, (0 : E)) := by
      simp only [fun_iteratedFDeriv_add_apply (((liftChart_contDiff hφ).of_le (nat_le_smooth (n + 1))).contDiffAt) contDiffAt_const, iteratedFDeriv_succ_const]
      simp

theorem liftChart_positive_jets_bound a b {φ}
    (hφ : ContDiff ℝ ∞ φ) m :
    ∃ B, 1 ≤ B ∧ ∀ j, 1 ≤ j → j ≤ m →
      ∀ z : ℝ × E, z.1 ∈ Icc a b → ‖iteratedFDeriv ℝ j (liftChart φ) z‖ ≤ B := by
  choose C hC hb using (show ∀ j : Fin (m + 1), ∃ C, 0 ≤ C ∧
      ∀ z ∈ (Icc a b) ×ˢ ({0} : Set E), ‖iteratedFDeriv ℝ (j : ℕ) (liftChart φ) z‖ ≤ C by
      intro j
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_singleton).exists_bound_of_continuousOn
        (((liftChart_contDiff hφ).continuous_iteratedFDeriv (nat_le_smooth j)).continuousOn :
          ContinuousOn (iteratedFDeriv ℝ (j : ℕ) (liftChart φ)) ((Icc a b) ×ˢ ({0} : Set E)))
      exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩)
  let B := max 1 (∑ j, C j)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro j hj hjm z hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let j' : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hjm⟩
  rw [liftChart_jet_aux_independent hφ k z.1 z.2]
  exact (hb j' (z.1, 0) ⟨hz, mem_singleton 0⟩).trans
    ((Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j')).trans (le_max_right _ _))

/-- A fixed radial coordinate map has a finite-order composition constant,
uniform on the full auxiliary strip, for actual multilinear derivative norms. -/
theorem radial_comp_finiteJets_uniform a b {φ}
    (hφ : ContDiff ℝ ∞ φ) m :
    ∃ K, 0 ≤ K ∧ ∀ (F : ℝ × E → V), ContDiff ℝ ∞ F →
      ∀ (z : ℝ × E), z.1 ∈ Icc a b → ∀ C, 0 ≤ C →
      (∀ i, i ≤ m → ‖iteratedFDeriv ℝ i F (liftChart φ z)‖ ≤ C) →
      ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j (F ∘ liftChart φ) z‖ ≤ K * C := by
  obtain ⟨B, hB, hb⟩ := liftChart_positive_jets_bound (E := E) a b hφ m
  refine ⟨(m.factorial : ℝ) * B ^ m, mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hB) _), ?_⟩
  intro F hF z hz C hC hA j hj
  calc
    _ ≤ (j.factorial : ℝ) * C * B ^ j := (norm_iteratedFDeriv_comp_le hF (liftChart_contDiff hφ) (nat_le_smooth j) z
        (fun i hi => hA i (hi.trans hj)) (fun i hi hij =>
          (hb i hi (hij.trans hj) z hz).trans (by
            calc
              B = B ^ (1 : ℕ) := by simp
              _ ≤ B ^ i := pow_le_pow_right₀ hB hi)))
    _ ≤ (m.factorial : ℝ) * C * B ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hC)
        (pow_le_pow_right₀ hB hj) (pow_nonneg (zero_le_one.trans hB) _)
        (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = ((m.factorial : ℝ) * B ^ m) * C := by ring

/-- Multiplication by a fixed smooth radial coefficient has a finite-order
constant, with all product-rule terms retained. -/
theorem radial_multiplier_finiteJets_uniform a b {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) m :
    ∃ K, 0 ≤ K ∧ ∀ (F : ℝ × E → V), ContDiff ℝ ∞ F →
      ∀ (z : ℝ × E), z.1 ∈ Icc a b → ∀ C, 0 ≤ C →
      (∀ i, i ≤ m → ‖iteratedFDeriv ℝ i F z‖ ≤ C) →
      ∀ j, j ≤ m →
        ‖iteratedFDeriv ℝ j (fun y => h y.1 • F y) z‖ ≤ K * C := by
  obtain ⟨B, hB, hb⟩ := cutoff_finiteJet_bound (E := E) a b h hh m
  refine ⟨(2 : ℝ) ^ m * B, mul_nonneg (by positivity) hB, ?_⟩
  intro F hF z hz C hC hA j hj
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => h y.1) z‖ * ‖iteratedFDeriv ℝ (j - i) F z‖ :=
      norm_iteratedFDeriv_smul_le (hh.comp contDiff_fst) hF z (nat_le_smooth j)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B * C := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb i ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans hj) z hz)
          (Nat.cast_nonneg _))
        (hA (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hB)
    _ = (2 : ℝ) ^ j * B * C := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ ((2 : ℝ) ^ m * B) * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB) hC

end FiniteJets

/-! ### Weighted source normalization -/

section Weighted

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [CompleteSpace V]

end Weighted

end NavierStokes.RadialPullback
