module

public import NavierStokes.HeatSwitchCone
public import NavierStokes.MatchingDebtBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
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
public import Init.Tactics
open Real

@[expose] public section

/-!
# The actual restore and five-row repair interval

The interval has fixed logarithmic coordinates `[-8,-5]`.  Endpoint drift
and the actual repair coefficients are the only perturbation parameters.
All histories are recovered from the exact five-row match at the right end.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open NavierStokes.OutgoingProfile (Profile)

namespace NavierStokes.RepairConeBounds
open scoped Topology ContDiff BigOperators

abbrev Point := ℝ × ℝ
abbrev Coeff := FiveProfileMoments.Coeff
abbrev Parameter := ℝ × Coeff
abbrev Control := Parameter × Parameter
abbrev Raw := Parameter × Point

noncomputable def window : Set Point := Icc (-8) (-5) ×ˢ Icc (-1) 1

noncomputable def freeU (F : Profile) (z : Raw) : ℝ :=
  4 * z.2.2 + (1 - OutgoingSchedule.sigma (z.2.1 + 8)) * z.1.1 +
    NominalProfile.idealAmplitude F z.2.2 *
      FiveProfileMoments.u NominalProfile.resetPatch z.1.2 (exp z.2.1)

noncomputable def freeE (F : Profile) (z : Raw) : ℝ :=
  NominalProfile.idealAmplitude F z.2.2 * (exp (z.2.1 / 10) +
    FiveProfileMoments.e NominalProfile.resetPatch z.1.2 (exp z.2.1))

theorem freeU_contDiff F : ContDiff ℝ ∞ (freeU F) := ((contDiff_const.mul contDiff_snd.snd).add
    ((contDiff_const.sub (OutgoingSchedule.sigma_contDiff.comp
      (contDiff_snd.fst.add contDiff_const))).mul contDiff_fst.fst)).add
    (((NominalProfile.idealAmplitude_smooth F).comp contDiff_snd.snd).mul (show ContDiff ℝ ∞ (fun z : Raw =>
      FiveProfileMoments.u NominalProfile.resetPatch z.1.2 (Real.exp z.2.1)) by
        unfold FiveProfileMoments.u FiveProfileMoments.correction
        apply ContDiff.sum
        intro i _
        exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst.snd.fst).mul
          ((FiveProfileMoments.bump_contDiff NominalProfile.resetPatch.leftHalf i).comp contDiff_snd.fst.exp)))

theorem freeE_contDiff F : ContDiff ℝ ∞ (freeE F) := ((NominalProfile.idealAmplitude_smooth F).comp contDiff_snd.snd).mul
    ((contDiff_snd.fst.div_const 10).exp.add (show ContDiff ℝ ∞ (fun z : Raw =>
      FiveProfileMoments.e NominalProfile.resetPatch z.1.2 (Real.exp z.2.1)) by
        unfold FiveProfileMoments.e FiveProfileMoments.correction
        apply ContDiff.sum
        intro i _
        exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst.snd.snd).mul
          ((FiveProfileMoments.bump_contDiff NominalProfile.resetPatch.rightHalf i).comp contDiff_snd.fst.exp)))

@[simp] theorem freeU_zero F p : freeU F (0, p) = 4 * p.2 := by
  simp [freeU, FiveProfileMoments.u, FiveProfileMoments.correction]

@[simp] theorem freeE_zero F p :
    freeE F (0, p) = NominalProfile.idealAmplitude F p.2 * exp (p.1 / 10) := by
  simp [freeE, FiveProfileMoments.e, FiveProfileMoments.correction]

theorem freeU_zero_clean F {p} (hp : p.1 ≤ 0) :
    freeU F (0, p) = F.logU p := by
  rw [freeU_zero]
  exact (OutgoingHistories.U_ideal F.data F.amp p.2 hp).symm

theorem freeE_zero_clean F {p} (hp : p.1 ≤ 0) :
    freeE F (0, p) = F.logE p := by
  rw [freeE_zero]
  exact (OutgoingHistories.E_ideal F.reset p.2 hp).symm

noncomputable def rawPoint (z : Control × Point) : Raw := (z.1.1, z.2)
noncomputable def value (f : Raw → ℝ) (z : Control × Point) : ℝ := f (rawPoint z)
noncomputable def radialJet (f : Raw → ℝ) (z : Control × Point) : ℝ :=
  fderiv ℝ f (rawPoint z) (0, (1, 0))
noncomputable def parameterJet (f : Raw → ℝ) (z : Control × Point) : ℝ :=
  fderiv ℝ f (rawPoint z) (z.1.2, (0, 1))

theorem rawPoint_contDiff : ContDiff ℝ ∞ rawPoint := contDiff_fst.fst.prodMk contDiff_snd
theorem value_contDiff {f} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (value f) :=
  hf.comp rawPoint_contDiff
theorem radialJet_contDiff {f} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radialJet f) :=
  ((hf.fderiv_right (m := ∞) (by simp)).comp rawPoint_contDiff).clm_apply contDiff_const
theorem parameterJet_contDiff {f} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (parameterJet f) :=
  ((hf.fderiv_right (m := ∞) (by simp)).comp rawPoint_contDiff).clm_apply
    (contDiff_fst.snd.prodMk contDiff_const)

noncomputable def finitePrefix (f : Raw → ℝ) (z : Raw) : ℝ :=
  ∫ t in (-5 : ℝ)..z.2.1, f (z.1, (t, z.2.2))

theorem finitePrefix_contDiff {f} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (finitePrefix f) := ((HeatedOutgoing.anchoredPrimitive_contDiff
      (P := Parameter × ℝ) (fun z => f (z.1.1, (z.2, z.1.2))) (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd) : ContDiff ℝ ∞ (fun z : (Parameter × ℝ) × ℝ => (z.1.1, (z.2, z.1.2)) :
          ((Parameter × ℝ) × ℝ) → Raw))) (-5)).comp ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst : ContDiff ℝ ∞ (fun z : Raw => ((z.1, z.2.2), z.2.1))))

noncomputable def freeM (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.M F.data F.amp z.2 + finitePrefix
    (fun q => exp q.2.1 * (freeU F q - F.logU q.2)) z
noncomputable def freeI (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.I F.reset z.2 + finitePrefix
    (fun q => exp (3 * q.2.1 / 2) * (freeE F q - F.logE q.2)) z
noncomputable def freeJ (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.J F.reset F.amp z.2 + finitePrefix
    (fun q => exp (3 * q.2.1 / 2) *
      (freeE F q * freeU F q - F.logE q.2 * F.logU q.2)) z
noncomputable def freeS (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.S F.reset F.amp z.2 + finitePrefix
    (fun q => exp q.2.1 *
      ((freeU F q ^ 2 - freeE F q ^ 2 / 2) - (F.logU q.2 ^ 2 - F.logE q.2 ^ 2 / 2))) z
noncomputable def freePi (F : Profile) (z : Raw) : ℝ :=
  OutgoingHistories.Pi F.reset z.2 + (1 / 2 : ℝ) * finitePrefix
    (fun q => freeE F q ^ 2 - F.logE q.2 ^ 2) z

theorem freeM_contDiff F : ContDiff ℝ ∞ (freeM F) :=
  ((OutgoingHistories.M_smooth F.data F.amp_contDiff).comp contDiff_snd).add
    (finitePrefix_contDiff (contDiff_snd.fst.exp.mul
      ((freeU_contDiff F).sub (F.logU_contDiff.comp contDiff_snd))))
theorem freeI_contDiff F : ContDiff ℝ ∞ (freeI F) :=
  ((OutgoingHistories.I_smooth F.reset).comp contDiff_snd).add
    (finitePrefix_contDiff (((contDiff_const.mul contDiff_snd.fst).div_const 2).exp.mul
      ((freeE_contDiff F).sub (F.logE_contDiff.comp contDiff_snd))))
theorem freeJ_contDiff F : ContDiff ℝ ∞ (freeJ F) :=
  ((OutgoingHistories.J_smooth F.reset F.amp_contDiff).comp contDiff_snd).add
    (finitePrefix_contDiff (((contDiff_const.mul contDiff_snd.fst).div_const 2).exp.mul
      (((freeE_contDiff F).mul (freeU_contDiff F)).sub
        ((F.logE_contDiff.comp contDiff_snd).mul (F.logU_contDiff.comp contDiff_snd)))))
theorem freeS_contDiff F : ContDiff ℝ ∞ (freeS F) :=
  ((OutgoingHistories.S_smooth F.reset F.amp_contDiff).comp contDiff_snd).add
    (finitePrefix_contDiff (contDiff_snd.fst.exp.mul
      ((((freeU_contDiff F).pow 2).sub (((freeE_contDiff F).pow 2).div_const 2)).sub
        (((F.logU_contDiff.comp contDiff_snd).pow 2).sub
          (((F.logE_contDiff.comp contDiff_snd).pow 2).div_const 2)))))
theorem freePi_contDiff F : ContDiff ℝ ∞ (freePi F) :=
  ((OutgoingHistories.Pi_smooth F.reset).comp contDiff_snd).add
    (contDiff_const.mul (finitePrefix_contDiff
      (((freeE_contDiff F).pow 2).sub ((F.logE_contDiff.comp contDiff_snd).pow 2))))

theorem finitePrefix_zero {f} {p} (hp : p.1 ≤ 0)
    (hf : ∀ y ≤ 0, f (0, (y, p.2)) = 0) : finitePrefix f (0, p) = 0 := by
  change (∫ t in (-5 : ℝ)..p.1, f (0, (t, p.2))) = 0
  rw [(show (∫ t in (-5 : ℝ)..p.1, f (0, (t, p.2))) = ∫ t in (-5 : ℝ)..p.1, (0 : ℝ) by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hf t (ht.2.trans (max_le (by norm_num) hp))), intervalIntegral.integral_zero]

theorem freeM_zero F {p} (hp : p.1 ≤ 0) :
    freeM F (0, p) = OutgoingHistories.M F.data F.amp p := by
  unfold freeM
  rw [finitePrefix_zero hp]
  · simp
  · intro y hy
    simp [freeU_zero_clean F (p := (y, p.2)) hy, sub_self, mul_zero]

theorem freeI_zero F {p} (hp : p.1 ≤ 0) :
    freeI F (0, p) = OutgoingHistories.I F.reset p := by
  unfold freeI
  rw [finitePrefix_zero hp]
  · simp
  · intro y hy
    simp [freeE_zero_clean F (p := (y, p.2)) hy, sub_self, mul_zero]

theorem freeJ_zero F {p} (hp : p.1 ≤ 0) :
    freeJ F (0, p) = OutgoingHistories.J F.reset F.amp p := by
  unfold freeJ
  rw [finitePrefix_zero hp]
  · simp
  · intro y hy
    simp [freeE_zero_clean F (p := (y, p.2)) hy,
      freeU_zero_clean F (p := (y, p.2)) hy, sub_self, mul_zero]

theorem radialJet_hasDerivAt {f} (hf : ContDiff ℝ ∞ f)
    v p :
    HasDerivAt (fun y => value f (v, (y, p.2))) (radialJet f (v, p)) p.1 := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) : HasDerivAt (fun y => (v.1, (y, p.2)) : ℝ → Raw) (0, (1, 0)) p.1)

theorem parameterJet_hasDerivAt {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f)
    {g} {g'} {eta} (hg : HasDerivAt g g' eta) y :
    HasDerivAt (fun e => f (g e, (y, e))) (parameterJet f ((g eta, g'), (y, eta))) eta := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (hg.prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) : HasDerivAt (fun e => (g e, (y, e)) : ℝ → Raw) (g', (0, 1)) eta)

theorem parameterJet_zero {f : Raw → ℝ} {g : Point → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {p} (he : ∀ eta, f (0, (p.1, eta)) = g (p.1, eta)) :
    parameterJet f (0, p) = OutgoingHistories.dEta g p := by
  have hd := parameterJet_hasDerivAt hf (hasDerivAt_const p.2 (0 : Parameter)) p.1
  rw [(funext he : (fun eta => f (0, (p.1, eta))) = (fun eta => g (p.1, eta)))] at hd
  exact hd.unique (OutgoingHistories.dEta_hasDerivAt hg p)

noncomputable def endpointError {F : Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (eta : ℝ) : ℝ := c.initialAxial eta - 4 * eta
noncomputable def dataParameter {F : Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (eta : ℝ) : Parameter :=
  (endpointError c eta, NominalProfile.resetCoefficients F c.debt eta)
noncomputable def controls {F : Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (eta : ℝ) : Control :=
  (dataParameter c eta,
    (deriv (endpointError c) eta, deriv (NominalProfile.resetCoefficients F c.debt) eta))

theorem dataParameter_hasDerivAt {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) {eta} (heta : eta ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt eta) :
    HasDerivAt (dataParameter c) (controls c eta).2 eta := (((c.initialAxial_smooth.contDiffAt (ReferencePath.parameterInterval_open.mem_nhds heta)).sub
      (contDiff_const.mul contDiff_id).contDiffAt : ContDiffAt ℝ ∞ (endpointError c) eta).differentiableAt (by simp)).hasDerivAt.prodMk
    ((c.coefficients_smoothAt heta hs).differentiableAt (by simp)).hasDerivAt

theorem controls_norm {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) {eps}
    (hG : JetBounds.FiniteJetBound 1 (endpointError c) (Icc (-1) 1) eps)
    (hc : JetBounds.FiniteJetBound 1 (NominalProfile.resetCoefficients F c.debt) (Icc (-1) 1) eps)
    {eta} (heta : eta ∈ Icc (-1) 1) : ‖controls c eta‖ ≤ eps := by
  have hdG := hG 1 le_rfl eta heta
  have hdc := hc 1 le_rfl eta heta
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at hdG hdc
  simp only [controls, dataParameter, Prod.norm_mk]
  exact max_le (max_le (hG.norm_le heta) (hc.norm_le heta)) (max_le hdG hdc)

theorem actual_fields {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (hsep : c.separation ≤ exp (-8))
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval) :
    c.normalizedU (exp p.1, p.2) = freeU F (dataParameter c p.2, p) ∧
    c.normalizedE (exp p.1, p.2) = freeE F (dataParameter c p.2, p) := by
  have hb := c.base_restore_segment (hsep.trans (exp_le_exp.2 hy.1) : c.separation ≤ exp p.1) (exp_le_exp.2 hy.2 : exp p.1 ≤ NominalProfile.matchFraction) heta
  constructor
  · change NominalProfile.baseU F A.normalization c.seedU (exp p.1, p.2) + _ = _
    rw [hb.1]
    simp only [ShapeTransition.restore, log_exp, freeU, dataParameter, endpointError,
      NominalProfile.Controls.debt]
    ring
  · change NominalProfile.baseE F A.normalization c.shapeTime c.initialShape c.seedF (exp p.1, p.2) + _ = _
    rw [hb.2]
    simp only [NominalProfile.idealE, rpow_def_of_pos (exp_pos p.1), log_exp,
      freeE, dataParameter, NominalProfile.Controls.debt]
    rw [show p.1 * (1 / 10 : ℝ) = p.1 / 10 by ring]
    ring

theorem integral_exp_Iic (f : ℝ → ℝ) y :
    (∫ x in Ioc 0 (exp y), f x) = ∫ t in Iic y, exp t * f (exp t) := by
  rw [← image_exp_Iic,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn]
  simp [abs_of_pos (exp_pos _), smul_eq_mul]

noncomputable def logRows (F : Profile) (p : Point) : Fin 5 → ℝ :=
  ![OutgoingHistories.M F.data F.amp p,
    sqrt 2 * OutgoingHistories.I F.reset p,
    sqrt 2 * OutgoingHistories.J F.reset F.amp p,
    OutgoingHistories.S F.reset F.amp p,
    OutgoingHistories.Pi F.reset p - F.axisDatum p.2]

noncomputable def freeRows (F : Profile) (z : Raw) : Fin 5 → ℝ :=
  ![freeM F z, sqrt 2 * freeI F z, sqrt 2 * freeJ F z, freeS F z,
    freePi F z - F.axisDatum z.2.2]

noncomputable def logDensity (U E : ℝ) (y : ℝ) : Fin 5 → ℝ :=
  ![exp y * U, sqrt 2 * exp (3 * y / 2) * E,
    sqrt 2 * exp (3 * y / 2) * E * U,
    exp y * (U ^ 2 - E ^ 2 / 2), E ^ 2 / 2]

theorem density_comp_exp (U E : NominalProfile.Field) y eta i :
    exp y * NominalProfile.density (fun x => U (x, eta)) (fun x => E (x, eta))
      (exp y) i = logDensity (U (exp y, eta)) (E (exp y, eta)) y i := by
  have hs : sqrt (2 * exp y) = sqrt 2 * exp (y / 2) := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), exp_half]
  have he : exp y * exp (y / 2) = exp (3 * y / 2) := by
    rw [← exp_add]
    congr 1
    ring
  fin_cases i
  · rfl
  · change exp y * (sqrt (2 * exp y) * E (exp y, eta)) =
      sqrt 2 * exp (3 * y / 2) * E (exp y, eta)
    rw [hs]
    calc
      _ = sqrt 2 * (exp y * exp (y / 2)) * E (exp y, eta) := by ring
      _ = _ := by rw [he]
  · change exp y * (U (exp y, eta) * sqrt (2 * exp y) * E (exp y, eta)) =
      sqrt 2 * exp (3 * y / 2) * E (exp y, eta) * U (exp y, eta)
    rw [hs]
    calc
      _ = sqrt 2 * (exp y * exp (y / 2)) * E (exp y, eta) * U (exp y, eta) := by ring
      _ = _ := by rw [he]
  · rfl
  · change exp y * (E (exp y, eta) ^ 2 / (2 * exp y)) = E (exp y, eta) ^ 2 / 2
    field_simp [exp_ne_zero]

/-- Every stock is recovered backwards from the actual five-row match at
the right endpoint. No estimate for the stocks is an input. -/
theorem actual_moments {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (hsep : c.separation ≤ exp (-8))
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) :
    NominalProfile.moments c.normalizedU c.normalizedE (exp p.1) p.2 =
      freeRows F (dataParameter c p.2, p) := by
  have hA := c.moments_at_match hsep heta hs
  ext i
  have hd := (fun {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
      (hf : IntegrableOn f (Ioc 0 b)) (hg : IntegrableOn g (Ioc 0 b))
      (hA : (∫ x in Ioc 0 b, f x) = ∫ x in Ioc 0 b, g x) ↦ show (∫ x in Ioc 0 a, f x) - (∫ x in Ioc 0 a, g x) =
        -(∫ x in Ioc a b, f x - g x) by
      have hfs := NominalProfile.prefix_integral_split ha hab hf
      have hgs := NominalProfile.prefix_integral_split ha hab hg
      have hi : Ioc a b ⊆ Ioc (0 : ℝ) b := fun _ hx => ⟨ha.trans_lt hx.1, hx.2⟩
      rw [integral_sub (hf.mono_set hi) (hg.mono_set hi)]
      linarith) (exp_pos p.1).le (exp_le_exp.2 hy.2 : exp p.1 ≤ NominalProfile.matchFraction)
    ((fun {F : Profile} {A : NominalProfile.AxisStage F}
      c (hsep : c.separation ≤ exp (-8))
      {eta : ℝ} (heta : eta ∈ ReferencePath.parameterInterval) i ↦ show IntegrableOn (fun x => NominalProfile.density (fun t => c.normalizedU (t, eta))
        (fun t => c.normalizedE (t, eta)) x i) (Ioc 0 NominalProfile.matchFraction) by
        exact NominalProfile.corrected_density_integrable F
          (NominalProfile.baseU F A.normalization c.seedU)
          (NominalProfile.baseE F A.normalization c.shapeTime c.initialShape c.seedF) c.debt
          eta NominalProfile.matchFraction
          (fun x hx => NominalProfile.baseU_ideal F A.normalization_pos hx c.seedU eta)
          (NominalProfile.baseE_ideal F A.normalization_pos c.shapeTime_pos hsep c.initialShape
            c.seedF eta (c.held_on_patch hsep heta))
          (c.base_density_integrable hsep NominalProfile.matchFraction_pos.le heta) i) c hsep heta i)
    (NominalProfile.outgoing_density_integrable F p.2 NominalProfile.matchFraction i)
    (congrFun hA i)
  change NominalProfile.moments c.normalizedU c.normalizedE (exp p.1) p.2 i -
    NominalProfile.moments F.U F.E (exp p.1) p.2 i = _ at hd
  rw [(fun F p ↦ show NominalProfile.moments F.U F.E (exp p.1) p.2 = logRows F p by
      have hs (t : ℝ) : sqrt (2 * exp t) = sqrt 2 * exp (t / 2) := by
        rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), exp_half]
      have hw (t : ℝ) : exp t * exp (t / 2) = exp (3 * t / 2) := by
        rw [← exp_add]
        congr 1
        ring
      ext i
      fin_cases i <;> simp only [NominalProfile.moments, logRows, NominalProfile.density]
      · rw [integral_exp_Iic, OutgoingHistories.M_eq_integral F.data F.amp_contDiff]
        simp only [Profile.U, log_exp]
        rfl
      · rw [integral_exp_Iic, OutgoingHistories.I_eq_integral]
        simp only [Profile.E, log_exp, hs]
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change exp t * (sqrt 2 * exp (t / 2) * F.logE (t, p.2)) = _
        rw [show exp t * (sqrt 2 * exp (t / 2) * F.logE (t, p.2)) =
          sqrt 2 * (exp t * exp (t / 2)) * F.logE (t, p.2) by ring, hw]
        change sqrt 2 * exp (3 * t / 2) * F.logE (t, p.2) =
          sqrt 2 * (exp (3 * t / 2) * F.logE (t, p.2))
        ring
      · rw [integral_exp_Iic, OutgoingHistories.J_eq_integral F.reset F.amp_contDiff]
        simp only [Profile.U, Profile.E, log_exp, hs]
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change exp t * (F.logU (t, p.2) * (sqrt 2 * exp (t / 2)) * F.logE (t, p.2)) = _
        rw [show exp t * (F.logU (t, p.2) * (sqrt 2 * exp (t / 2)) * F.logE (t, p.2)) =
          sqrt 2 * (exp t * exp (t / 2)) * F.logE (t, p.2) * F.logU (t, p.2) by ring, hw]
        change sqrt 2 * exp (3 * t / 2) * F.logE (t, p.2) * F.logU (t, p.2) =
          sqrt 2 * (exp (3 * t / 2) * F.logE (t, p.2) * F.logU (t, p.2))
        ring
      · rw [integral_exp_Iic, OutgoingHistories.S_eq_integral F.reset F.amp_contDiff]
        simp only [Profile.U, Profile.E, log_exp]
        rfl
      · rw [integral_exp_Iic, OutgoingHistories.Pi_eq_past_integral, F.axisDatum_eq]
        simp only [add_sub_cancel_left, Profile.E, log_exp]
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change exp t * (F.logE (t, p.2) ^ 2 / (2 * exp t)) = F.logE (t, p.2) ^ 2 / 2
        field_simp [exp_ne_zero])] at hd
  change _ = -(∫ x in Ioc (exp p.1) (exp (-5)), _) at hd
  rw [(fun (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) ↦ show (∫ x in Ioc (exp a) (exp b), f x) =
        ∫ t in a..b, exp t * f (exp t) by
      rw [← image_exp_Ioc,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
          (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn,
        intervalIntegral.integral_of_le hab]
      simp only [abs_of_pos (exp_pos _), smul_eq_mul]) _ hy.2] at hd
  rw [(show (∫ t in p.1..(-5 : ℝ), exp t *
      (NominalProfile.density (fun u => c.normalizedU (u, p.2))
        (fun u => c.normalizedE (u, p.2)) (exp t) i -
       NominalProfile.density (fun u => F.U (u, p.2)) (fun u => F.E (u, p.2)) (exp t) i)) =
      ∫ t in p.1..(-5 : ℝ),
        logDensity (freeU F (dataParameter c p.2, (t, p.2)))
          (freeE F (dataParameter c p.2, (t, p.2))) t i -
          logDensity (F.logU (t, p.2)) (F.logE (t, p.2)) t i by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc p.1 (-5) := by simpa only [uIcc_of_le hy.2] using ht
      have hf := actual_fields c hsep (p := (t, p.2)) (⟨hy.1.trans ht'.1, ht'.2⟩ : t ∈ Icc (-8) (-5)) heta
      dsimp only
      rw [mul_sub, density_comp_exp, density_comp_exp, hf.1, hf.2]
      simp only [Profile.U, Profile.E, log_exp]), ← intervalIntegral.integral_symm] at hd
  have hf := (fun F z i ↦ show freeRows F z i - logRows F z.2 i = ∫ t in (-5 : ℝ)..z.2.1,
        logDensity (freeU F (z.1, (t, z.2.2))) (freeE F (z.1, (t, z.2.2))) t i -
          logDensity (F.logU (t, z.2.2)) (F.logE (t, z.2.2)) t i by
      fin_cases i
      · change (_ + ∫ t in (-5 : ℝ)..z.2.1, exp t *
                (freeU F (z.1, (t, z.2.2)) - F.logU (t, z.2.2))) - OutgoingHistories.M F.data F.amp z.2 = _
        rw [add_sub_cancel_left]
        apply intervalIntegral.integral_congr
        intro t _
        norm_num [logDensity]
        ring
      · change sqrt 2 * (_ + ∫ t in (-5 : ℝ)..z.2.1, exp (3 * t / 2) *
                (freeE F (z.1, (t, z.2.2)) - F.logE (t, z.2.2))) - sqrt 2 * _ = _
        rw [mul_add, add_sub_cancel_left, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        norm_num [logDensity]
        ring
      · change sqrt 2 * (_ + ∫ t in (-5 : ℝ)..z.2.1, exp (3 * t / 2) *
                (freeE F (z.1, (t, z.2.2)) * freeU F (z.1, (t, z.2.2)) -
                  F.logE (t, z.2.2) * F.logU (t, z.2.2))) - sqrt 2 * _ = _
        rw [mul_add, add_sub_cancel_left, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        norm_num [logDensity]
        ring
      · change (_ + ∫ t in (-5 : ℝ)..z.2.1, exp t *
                ((freeU F (z.1, (t, z.2.2)) ^ 2 - freeE F (z.1, (t, z.2.2)) ^ 2 / 2) -
                  (F.logU (t, z.2.2) ^ 2 - F.logE (t, z.2.2) ^ 2 / 2))) - OutgoingHistories.S F.reset F.amp z.2 = _
        rw [add_sub_cancel_left]
        apply intervalIntegral.integral_congr
        intro t _
        norm_num [logDensity]
        ring
      · change (_ + (1 / 2 : ℝ) * ∫ t in (-5 : ℝ)..z.2.1,
                freeE F (z.1, (t, z.2.2)) ^ 2 - F.logE (t, z.2.2) ^ 2) - _ - (_ - _) = _
        rw [show (OutgoingHistories.Pi F.reset z.2 + (1 / 2 : ℝ) *
            ∫ t in (-5 : ℝ)..z.2.1, freeE F (z.1, (t, z.2.2)) ^ 2 - F.logE (t, z.2.2) ^ 2) -
            F.axisDatum z.2.2 - (OutgoingHistories.Pi F.reset z.2 - F.axisDatum z.2.2) =
            (1 / 2 : ℝ) * ∫ t in (-5 : ℝ)..z.2.1,
              freeE F (z.1, (t, z.2.2)) ^ 2 - F.logE (t, z.2.2) ^ 2 by ring]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        norm_num [logDensity]
        ring) F (dataParameter c p.2, p) i
  dsimp only at hf
  linarith

open StressAlgebra

noncomputable def familyW (F : Profile) (z : Control × Point) : ℝ :=
  (exp z.2.1 - 2 * axialExponent F.data.h * z.2.2 * value (freeM F) z -
    coordinateFactor z.2.2 * parameterJet (freeM F) z) / exp z.2.1
noncomputable def angularNumerator (F : Profile) (z : Control × Point) : ℝ :=
  -familyW F z * (exp (3 * z.2.1 / 2) * value (freeE F) z) +
    ((1 - F.data.h) * value (freeI F) z - axialExponent F.data.h * z.2.2 * parameterJet (freeI F) z -
      coordinateFactor z.2.2 * parameterJet (freeJ F) z +
      2 * (F.data.h - axialExponent F.data.h) * z.2.2 * value (freeJ F) z)
noncomputable def familyQ (F : Profile) (z : Control × Point) : ℝ :=
  angularNumerator F z / (exp (3 * z.2.1 / 2) * value (freeE F) z)
noncomputable def familyN (F : Profile) (z : Control × Point) : ℝ :=
  -familyW F z * value (freeU F) z +
    axialExponent F.data.h * (value (freeM F) z - z.2.2 * parameterJet (freeM F) z) / exp z.2.1 +
    (4 * F.data.h * z.2.2 * value (freeS F) z - coordinateFactor z.2.2 * parameterJet (freeS F) z) /
      exp z.2.1 + 4 * velocityExponent F.data.h * z.2.2 * value (freePi F) z -
      coordinateFactor z.2.2 * parameterJet (freePi F) z
noncomputable def radialNumerator (F : Profile) (z : Control × Point) : ℝ :=
  value (freeE F) z - 2 * radialJet (freeE F) z
noncomputable def familyA (F : Profile) (z : Control × Point) : ℝ :=
  radialNumerator F z / value (freeE F) z
noncomputable def familyB (F : Profile) (z : Control × Point) : ℝ :=
  -2 * radialJet (freeU F) z / value (freeE F) z
noncomputable def familyP1 (F : Profile) (z : Control × Point) : ℝ :=
  exp z.2.1 * familyQ F z / NaturalAxisData.L F.data.h z.2.2
noncomputable def familyP2 (F : Profile) (z : Control × Point) : ℝ :=
  exp z.2.1 * familyN F z / (NaturalAxisData.L F.data.h z.2.2 * value (freeE F) z)
noncomputable def familySpeed (F : Profile) (z : Control × Point) : ℝ :=
  ActivationContinuation.shearSize (familyA F z) (familyB F z)
noncomputable def familyProjection (F : Profile) (z : Control × Point) : ℝ :=
  ActivationContinuation.projection (familyP1 F z) (familyP2 F z) (familyA F z) (familyB F z)

theorem coordinateFactor_contDiff : ContDiff ℝ ∞ (fun z : Control × Point => coordinateFactor z.2.2) :=
  contDiff_const.sub (contDiff_snd.snd.pow 2)
theorem L_contDiff (F : Profile) : ContDiff ℝ ∞ (fun z : Control × Point => NaturalAxisData.L F.data.h z.2.2) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_snd.snd.pow 2))

theorem familyW_contDiff F : ContDiff ℝ ∞ (familyW F) :=
  ((contDiff_snd.fst.exp.sub ((contDiff_const.mul contDiff_snd.snd).mul
    (value_contDiff (freeM_contDiff F)))).sub
      (coordinateFactor_contDiff.mul (parameterJet_contDiff (freeM_contDiff F)))).div
        contDiff_snd.fst.exp (fun _ => exp_ne_zero _)

theorem angularNumerator_contDiff F : ContDiff ℝ ∞ (angularNumerator F) :=
  ((familyW_contDiff F).neg.mul (((contDiff_const.mul contDiff_snd.fst).div_const 2).exp.mul
    (value_contDiff (freeE_contDiff F)))).add
    ((((contDiff_const.mul (value_contDiff (freeI_contDiff F))).sub
      ((contDiff_const.mul contDiff_snd.snd).mul (parameterJet_contDiff (freeI_contDiff F)))).sub
      (coordinateFactor_contDiff.mul (parameterJet_contDiff (freeJ_contDiff F)))).add
      ((contDiff_const.mul contDiff_snd.snd).mul (value_contDiff (freeJ_contDiff F))))

theorem familyN_contDiff F : ContDiff ℝ ∞ (familyN F) := (((((familyW_contDiff F).neg.mul (value_contDiff (freeU_contDiff F))).add
    ((contDiff_const.mul ((value_contDiff (freeM_contDiff F)).sub (contDiff_snd.snd.mul (parameterJet_contDiff (freeM_contDiff F))))).div contDiff_snd.fst.exp
      (fun _ => Real.exp_ne_zero _))).add
    ((((contDiff_const.mul contDiff_snd.snd).mul (value_contDiff (freeS_contDiff F))).sub (coordinateFactor_contDiff.mul (parameterJet_contDiff (freeS_contDiff F)))).div
      contDiff_snd.fst.exp (fun _ => Real.exp_ne_zero _))).add
    ((contDiff_const.mul contDiff_snd.snd).mul (value_contDiff (freePi_contDiff F)))).sub (coordinateFactor_contDiff.mul (parameterJet_contDiff (freePi_contDiff F)))

theorem radialNumerator_contDiff F : ContDiff ℝ ∞ (radialNumerator F) :=
  (value_contDiff (freeE_contDiff F)).sub (contDiff_const.mul (radialJet_contDiff (freeE_contDiff F)))

noncomputable def regular (F : Profile) : Set (Control × Point) :=
  {z | value (freeE F) z ≠ 0 ∧ radialNumerator F z ≠ 0 ∧ NaturalAxisData.L F.data.h z.2.2 ≠ 0}

theorem regular_isOpen F : IsOpen (regular F) :=
  (isOpen_ne_fun (value_contDiff (freeE_contDiff F)).continuous continuous_const).inter
    ((isOpen_ne_fun (radialNumerator_contDiff F).continuous continuous_const).inter
      (isOpen_ne_fun (L_contDiff F).continuous continuous_const))
theorem familyA_ne F {z} (hz : z ∈ regular F) : familyA F z ≠ 0 :=
  div_ne_zero hz.2.1 hz.1
theorem familyA_contDiffOn F : ContDiffOn ℝ ∞ (familyA F) (regular F) :=
  (radialNumerator_contDiff F).contDiffOn.div (value_contDiff (freeE_contDiff F)).contDiffOn
    (fun _ hz => hz.1)
theorem familyB_contDiffOn F : ContDiffOn ℝ ∞ (familyB F) (regular F) :=
  (contDiff_const.mul (radialJet_contDiff (freeU_contDiff F))).contDiffOn.div
    (value_contDiff (freeE_contDiff F)).contDiffOn (fun _ hz => hz.1)
theorem familyQ_contDiffOn F : ContDiffOn ℝ ∞ (familyQ F) (regular F) :=
  (angularNumerator_contDiff F).contDiffOn.div
    ((((contDiff_const.mul contDiff_snd.fst).div_const 2).exp).mul
      (value_contDiff (freeE_contDiff F))).contDiffOn
    (fun _ hz => mul_ne_zero (exp_ne_zero _) hz.1)

theorem familyW_zero F {p} (hp : p.1 ≤ 0) :
    familyW F (0, p) = OutgoingHistories.W F.data F.amp p := by
  have hM : value (freeM F) (0, p) = OutgoingHistories.M F.data F.amp p := freeM_zero F hp
  rw [familyW, hM, (parameterJet_zero (freeM_contDiff F) (OutgoingHistories.M_smooth F.data F.amp_contDiff)
      (p := p) (fun eta => freeM_zero F (p := (p.1, eta)) hp))]
  rfl

theorem familyQ_zero F {p} (hp : p.1 ≤ 0) :
    familyQ F (0, p) = OutgoingHistories.Qs F.reset F.amp p := by
  have hE : value (freeE F) (0, p) = F.logE p := freeE_zero_clean F hp
  have hI : value (freeI F) (0, p) = OutgoingHistories.I F.reset p := freeI_zero F hp
  have hJ : value (freeJ F) (0, p) = OutgoingHistories.J F.reset F.amp p := freeJ_zero F hp
  rw [familyQ, angularNumerator, familyW_zero F hp, hE, hI, hJ, (parameterJet_zero (freeI_contDiff F) (OutgoingHistories.I_smooth F.reset)
      (p := p) (fun eta => freeI_zero F (p := (p.1, eta)) hp)), (parameterJet_zero (freeJ_contDiff F) (OutgoingHistories.J_smooth F.reset F.amp_contDiff)
      (p := p) (fun eta => freeJ_zero F (p := (p.1, eta)) hp)),
    OutgoingHistories.Qs_integrated]
  rw [show OutgoingHistories.X p * OutgoingHistories.H F.reset p =
    exp (3 * p.1 / 2) * F.logE p from OutgoingHistories.angularWeight_eq F.reset p]
  have hne : F.logE p ≠ 0 := (OutgoingHistories.E_pos F.reset p).ne'
  field_simp [hne, exp_ne_zero]

theorem familyA_zero F p : familyA F (0, p) = 4 / 5 := by
  rw [familyA, radialNumerator, (fun F p ↦ show radialJet (freeE F) (0, p) = value (freeE F) (0, p) / 10 by
      have hd := radialJet_hasDerivAt (freeE_contDiff F) (0 : Control) p
      rw [(show (fun y => value (freeE F) (0, (y, p.2))) =
          (fun y => NominalProfile.idealAmplitude F p.2 * exp (y / 10)) by
          funext y
          exact freeE_zero F _)] at hd
      change _ = freeE F (0, p) / 10
      rw [freeE_zero, (hd.unique ((((hasDerivAt_id p.1).div_const 10).exp).const_mul
          (NominalProfile.idealAmplitude F p.2)))]
      simp [id_eq]
      ring)]
  have he : 0 < value (freeE F) (0, p) := by
    change 0 < freeE F (0, p)
    rw [freeE_zero]
    exact mul_pos (NominalProfile.idealAmplitude_pos F p.2) (exp_pos _)
  field_simp [he.ne'] ; ring

theorem familyB_zero F p : familyB F (0, p) = 0 := by
  simp [familyB, (fun F p ↦ show radialJet (freeU F) (0, p) = 0 by
      have hd := radialJet_hasDerivAt (freeU_contDiff F) (0 : Control) p
      rw [(show (fun y => value (freeU F) (0, (y, p.2))) = (fun _ => 4 * p.2) by
          funext y
          exact freeU_zero F _)] at hd
      exact hd.unique (hasDerivAt_const _ _)), mul_zero, zero_div]

theorem zero_regular F {p} (hp : p ∈ window) : (0, p) ∈ regular F := by
  refine ⟨(show 0 < value (freeE F) (0, p) by
      change 0 < freeE F (0, p)
      rw [freeE_zero]
      exact mul_pos (NominalProfile.idealAmplitude_pos F p.2) (exp_pos _)).ne', ?_, ?_⟩
  · intro hz
    have ha := familyA_zero F p
    simp [familyA, hz, zero_div] at ha
    norm_num at ha
  · exact (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      ((sq_le_one_iff_abs_le_one p.2).2 (abs_le.2 hp.2))).ne'

/-- All field jets and stock jets used in the actual integrated stresses. -/
noncomputable def observations (F : Profile) (z : Control × Point) : Fin 22 → ℝ :=
  ![value (freeE F) z, value (freeU F) z, radialJet (freeE F) z, radialJet (freeU F) z,
    parameterJet (freeE F) z, parameterJet (freeU F) z,
    value (freeM F) z, value (freeI F) z, value (freeJ F) z, value (freeS F) z, value (freePi F) z,
    parameterJet (freeM F) z, parameterJet (freeI F) z, parameterJet (freeJ F) z,
    parameterJet (freeS F) z, parameterJet (freePi F) z,
    familyQ F z, familyN F z, familyA F z, familyB F z, familySpeed F z, familyProjection F z]

theorem observations_contDiffOn F : ContDiffOn ℝ ∞ (observations F) (regular F) := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_succ]
  · exact (value_contDiff (freeE_contDiff F)).contDiffOn
  · exact (value_contDiff (freeU_contDiff F)).contDiffOn
  · exact (radialJet_contDiff (freeE_contDiff F)).contDiffOn
  · exact (radialJet_contDiff (freeU_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeE_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeU_contDiff F)).contDiffOn
  · exact (value_contDiff (freeM_contDiff F)).contDiffOn
  · exact (value_contDiff (freeI_contDiff F)).contDiffOn
  · exact (value_contDiff (freeJ_contDiff F)).contDiffOn
  · exact (value_contDiff (freeS_contDiff F)).contDiffOn
  · exact (value_contDiff (freePi_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeM_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeI_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeJ_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freeS_contDiff F)).contDiffOn
  · exact (parameterJet_contDiff (freePi_contDiff F)).contDiffOn
  · exact familyQ_contDiffOn F
  · exact (familyN_contDiff F).contDiffOn
  · exact familyA_contDiffOn F
  · exact familyB_contDiffOn F
  · exact ((familyA_contDiffOn F).mul (contDiffOn_const.add
            (((familyB_contDiffOn F).div (familyA_contDiffOn F) (fun _ hz => familyA_ne F hz)).pow 2)) : ContDiffOn ℝ ∞ (familySpeed F) (regular F))
  · exact (show ContDiffOn ℝ ∞ (familyProjection F) (regular F) by
            exact (((contDiffOn_snd.fst.exp.mul (familyQ_contDiffOn F)).div (L_contDiff F).contDiffOn
                (fun _ hz => hz.2.2) : ContDiffOn ℝ ∞ (familyP1 F) (regular F))).add ((((contDiffOn_snd.fst.exp.mul (familyN_contDiff F).contDiffOn).div
                (((L_contDiff F).mul (value_contDiff (freeE_contDiff F))).contDiffOn)
                (fun _ hz => mul_ne_zero hz.2.2 hz.1) : ContDiffOn ℝ ∞ (familyP2 F) (regular F))).mul
              ((familyB_contDiffOn F).div (familyA_contDiffOn F) (fun _ hz => familyA_ne F hz))))

noncomputable def chart (R : ℝ) (p : Point) : Point := (R * exp p.1, p.2)
noncomputable def angularScale (R : ℝ) : ℝ := R * sqrt R * sqrt 2

theorem chart_mem {F} {A : NominalProfile.AxisStage F} (c : NominalProfile.Controls A)
    {p} (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) : chart c.radius p ∈ c.admissibleDomain.carrier :=
  c.admissible_nonnegative (mul_pos c.radius_pos (exp_pos _)).le heta hs

theorem parameter_admissible_eventually {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) {eta} (heta : eta ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt eta) :
    ∀ᶠ e in 𝓝 eta, e ∈ ReferencePath.parameterInterval ∧ NominalProfile.SmallDebt F c.debt e := by
  filter_upwards [((continuous_const.prodMk continuous_id).continuousAt (c.admissibleDomain.isOpen.mem_nhds (c.admissible_nonnegative le_rfl heta hs : (0, eta) ∈ c.admissibleDomain.carrier)) : ∀ᶠ e in 𝓝 eta, (0, e) ∈ c.admissibleDomain.carrier)] with e he
  exact ⟨he.1.2, he.2⟩

theorem physical_rows {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) hsep
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) i :
    ProfileHistories.primitive (NominalProfile.regularDensity (c.profiles hsep) · i)
      (chart c.radius p) =
      NominalProfile.dilationFactor c.radius i * freeRows F (dataParameter c p.2, p) i := by
  have hX : 0 < (chart c.radius p).1 := mul_pos c.radius_pos (exp_pos _)
  rw [(show ProfileHistories.primitive (NominalProfile.regularDensity (c.profiles hsep) · i)
      (chart c.radius p) = NominalProfile.moments c.U c.E (chart c.radius p).1 p.2 i by
      rw [ProfileHistories.primitive, intervalIntegral.integral_of_le hX.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact (congrArg (fun d => d i) (c.physical_density_eq hsep hx.1 p.2)).symm)]
  change NominalProfile.moments (NominalProfile.dilateField c.radius c.normalizedU)
    (NominalProfile.dilateField c.radius c.normalizedE) (c.radius * exp p.1) p.2 i = _
  rw [NominalProfile.moments_dilate c.radius c.radius_pos,
    mul_div_cancel_left₀ _ c.radius_pos.ne', actual_moments c hsep hy heta hs]

theorem physical_stock_values {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) hsep
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) :
    (c.profiles hsep).M (chart c.radius p) = c.radius * value (freeM F) (controls c p.2, p) ∧
    (c.profiles hsep).I (chart c.radius p) = angularScale c.radius * value (freeI F) (controls c p.2, p) ∧
    (c.profiles hsep).J (chart c.radius p) = angularScale c.radius * value (freeJ F) (controls c p.2, p) ∧
    (c.profiles hsep).S (chart c.radius p) = c.radius * value (freeS F) (controls c p.2, p) ∧
    (c.profiles hsep).pressure (chart c.radius p) = value (freePi F) (controls c p.2, p) := by
  have h0 := physical_rows c hsep hy heta hs 0
  have h1 := physical_rows c hsep hy heta hs 1
  have h2 := physical_rows c hsep hy heta hs 2
  have h3 := physical_rows c hsep hy heta hs 3
  have h4 := physical_rows c hsep hy heta hs 4
  change (c.profiles hsep).M (chart c.radius p) = c.radius * value (freeM F) (controls c p.2, p) at h0
  change (c.profiles hsep).I (chart c.radius p) =
    (c.radius * sqrt c.radius) * (sqrt 2 * value (freeI F) (controls c p.2, p)) at h1
  change (c.profiles hsep).J (chart c.radius p) =
    (c.radius * sqrt c.radius) * (sqrt 2 * value (freeJ F) (controls c p.2, p)) at h2
  change (c.profiles hsep).S (chart c.radius p) = c.radius * value (freeS F) (controls c p.2, p) at h3
  change ProfileHistories.primitive (c.f · ^ 2) (chart c.radius p) =
    1 * (value (freePi F) (controls c p.2, p) - F.axisDatum p.2) at h4
  refine ⟨h0, ?_, ?_, h3, ?_⟩
  · rw [h1, angularScale]
    ring
  · rw [h2, angularScale]
    ring
  · change F.axisDatum p.2 + ProfileHistories.primitive (c.f · ^ 2) (chart c.radius p) = _
    rw [h4]
    ring

theorem parameter_of_germ {D : ProfileHistories.RadialDomain} {H : Point → ℝ}
    (hH : ContDiffOn ℝ ∞ H D.carrier) {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f)
    {F} {A : NominalProfile.AxisStage F} (c : NominalProfile.Controls A)
    {p} (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) s X (hp : (X, p.2) ∈ D.carrier)
    (he : (fun eta => H (X, eta)) =ᶠ[𝓝 p.2]
      (fun eta => s * f (dataParameter c eta, (p.1, eta)))) :
    ProfileHistories.parameterPartial H (X, p.2) = s * parameterJet f (controls c p.2, p) := (ProfileHistories.parameterPartial_hasDerivAt D hH hp).unique
    (((parameterJet_hasDerivAt hf (dataParameter_hasDerivAt c heta hs) p.1).const_mul s).congr_of_eventuallyEq he)

theorem physical_stock_parameters {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) hsep
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) :
    ProfileHistories.parameterPartial (c.profiles hsep).M (chart c.radius p) =
      c.radius * parameterJet (freeM F) (controls c p.2, p) ∧
    ProfileHistories.parameterPartial (c.profiles hsep).I (chart c.radius p) =
      angularScale c.radius * parameterJet (freeI F) (controls c p.2, p) ∧
    ProfileHistories.parameterPartial (c.profiles hsep).J (chart c.radius p) =
      angularScale c.radius * parameterJet (freeJ F) (controls c p.2, p) ∧
    ProfileHistories.parameterPartial (c.profiles hsep).S (chart c.radius p) =
      c.radius * parameterJet (freeS F) (controls c p.2, p) ∧
    ProfileHistories.parameterPartial (c.profiles hsep).pressure (chart c.radius p) =
      parameterJet (freePi F) (controls c p.2, p) := by
  have hp := chart_mem c heta hs
  have hn := parameter_admissible_eventually c heta hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply parameter_of_germ (c.profiles hsep).M_smooth (freeM_contDiff F) c heta hs c.radius _ hp
    filter_upwards [hn] with e he
    exact (physical_stock_values c hsep (p := (p.1, e)) hy he.1 he.2).1
  · apply parameter_of_germ (c.profiles hsep).I_smooth (freeI_contDiff F) c heta hs (angularScale c.radius) _ hp
    filter_upwards [hn] with e he
    exact (physical_stock_values c hsep (p := (p.1, e)) hy he.1 he.2).2.1
  · apply parameter_of_germ (c.profiles hsep).J_smooth (freeJ_contDiff F) c heta hs (angularScale c.radius) _ hp
    filter_upwards [hn] with e he
    exact (physical_stock_values c hsep (p := (p.1, e)) hy he.1 he.2).2.2.1
  · apply parameter_of_germ (c.profiles hsep).S_smooth (freeS_contDiff F) c heta hs c.radius _ hp
    filter_upwards [hn] with e he
    exact (physical_stock_values c hsep (p := (p.1, e)) hy he.1 he.2).2.2.2.1
  · have h := parameter_of_germ (c.profiles hsep).pressure_smooth (freePi_contDiff F) c heta hs 1
      (chart c.radius p).1 hp ?_
    · simp [one_mul] at h
      exact h
    · filter_upwards [hn] with e he
      simp [one_mul]
      exact ((physical_stock_values c hsep (p := (p.1, e)) hy he.1 he.2).2.2.2.2)

theorem physical_field_values {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) hsep
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval) :
    (c.profiles hsep).U (chart c.radius p) = value (freeU F) (controls c p.2, p) ∧
      (c.profiles hsep).E (chart c.radius p) = value (freeE F) (controls c p.2, p) := by
  have hv := actual_fields c hsep hy heta
  constructor
  · change c.normalizedU ((c.radius * exp p.1) / c.radius, p.2) = _
    simp [mul_div_cancel_left₀ _ c.radius_pos.ne']
    exact hv.1
  · rw [c.profiles_E hsep (mul_pos c.radius_pos (exp_pos _))]
    change c.normalizedE ((c.radius * exp p.1) / c.radius, p.2) = _
    simp [mul_div_cancel_left₀ _ c.radius_pos.ne']
    exact hv.2

theorem sqrt_chart {R} (hR : 0 < R) y :
    sqrt (2 * (R * exp y)) = sqrt (2 * R) * exp (y / 2) := by grind [← mul_assoc, sqrt_mul, exp_half]

theorem angularScale_pos {R} (hR : 0 < R) : 0 < angularScale R := mul_pos (mul_pos hR (sqrt_pos.2 hR)) (sqrt_pos.2 (by norm_num))

theorem physicalE_smoothAt {D}
    (P : ProfileHistories.Profiles D) {p : Point} (hp : p ∈ D.carrier)
    (hX : 0 < p.1) : ContDiffAt ℝ ∞ P.E p :=
  ((contDiffAt_const.mul contDiffAt_fst).sqrt (by positivity)).mul
    (P.f_smooth.contDiffAt (D.isOpen.mem_nhds hp))

theorem derivative_eq_on_interval {f g} {dg a b y : ℝ} (hab : a < b)
    (hy : y ∈ Icc a b) (hf : DifferentiableAt ℝ f y) (hg : HasDerivAt g dg y)
    (he : EqOn f g (Icc a b)) : deriv f y = dg := (uniqueDiffOn_Icc hab y hy).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt (hg.hasDerivWithinAt.congr he (he hy) : HasDerivWithinAt f dg (Icc a b) y)

theorem shear_dilation_cancel {r z f} (hr : r ≠ 0) (hz : z ≠ 0) (hf : f ≠ 0)
    (X df : ℝ) :
    -2 * X * df / f = 1 - 2 * (r * (z * (1 / 2)) * f + r * z * (df * X)) / (r * z * f) := by grind [mul_div_mul_left _ _ (mul_ne_zero hr hz), mul_div_mul_left, mul_ne_zero]

/-- This chart identity uses actual radial derivatives and the square-root
relation between the regular angular profile and the physical angular field. -/
theorem physical_log_shears {D}
    (P : ProfileHistories.Profiles D) {R} (hR : 0 < R) p
    (hp : chart R p ∈ D.carrier) (hf : P.f (chart R p) ≠ 0) :
    ActivationContinuation.shearA P (chart R p) =
        1 - 2 * deriv (fun y => P.E (R * exp y, p.2)) p.1 / P.E (chart R p) ∧
      ActivationContinuation.shearB P (chart R p) =
        -2 * deriv (fun y => P.U (R * exp y, p.2)) p.1 / P.E (chart R p) := by
  have hc := (Real.hasDerivAt_exp p.1).const_mul R
  have hfd := (ProfileHistories.radialPartial_hasDerivAt D P.f_smooth hp).comp p.1 hc
  have hud := (ProfileHistories.radialPartial_hasDerivAt D P.U_smooth hp).comp p.1 hc
  have hr := (((hasDerivAt_id p.1).div_const 2).exp).const_mul (sqrt (2 * R))
  dsimp [chart, comp_def, id_eq] at hfd hud hr
  constructor
  · rw [(show (fun y => P.E (R * exp y, p.2)) =
      (fun y => (sqrt (2 * R) * exp (y / 2)) * P.f (R * exp y, p.2)) by
      funext y
      exact congrArg (· * P.f (R * Real.exp y, p.2)) (sqrt_chart hR y)), (hr.fun_mul hfd).deriv]
    change -2 * (R * exp p.1) * ProfileHistories.radialPartial P.f (chart R p) /
      P.f (chart R p) = _
    rw [show P.E (chart R p) = (sqrt (2 * R) * exp (p.1 / 2)) * P.f (chart R p) from
      congrArg (· * P.f (chart R p)) (sqrt_chart hR p.1)]
    exact shear_dilation_cancel (sqrt_pos.2 (by positivity)).ne'
      (exp_ne_zero _) hf _ _
  · rw [hud.deriv]
    unfold ActivationContinuation.shearB
    dsimp [chart]
    ring

theorem physical_shears {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) hsep
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) :
    ActivationContinuation.shearA (c.profiles hsep) (chart c.radius p) = familyA F (controls c p.2, p) ∧
      ActivationContinuation.shearB (c.profiles hsep) (chart c.radius p) = familyB F (controls c p.2, p) := by
  have hp := chart_mem c heta hs
  have hX : 0 < (chart c.radius p).1 := mul_pos c.radius_pos (exp_pos _)
  have hA : 0 < (c.profiles hsep).E (chart c.radius p) := by
    rw [c.profiles_E hsep hX]
    exact c.E_positive hsep hX heta hs
  have he := (physical_field_values c hsep hy heta).2
  have hd : deriv (fun y => (c.profiles hsep).U (c.radius * exp y, p.2)) p.1 =
        radialJet (freeU F) (controls c p.2, p) ∧
      deriv (fun y => (c.profiles hsep).E (c.radius * exp y, p.2)) p.1 =
        radialJet (freeE F) (controls c p.2, p) := by
    have hp := chart_mem c heta hs
    have hc : ContDiffAt ℝ ∞ (fun y => (c.radius * exp y, p.2)) p.1 :=
      (contDiffAt_const.mul contDiffAt_id.exp).prodMk contDiffAt_const
    constructor
    · apply derivative_eq_on_interval (by norm_num : (-8 : ℝ) < -5) hy
        (((c.profiles hsep).U_smooth.contDiffAt (c.admissibleDomain.isOpen.mem_nhds hp)).comp p.1 hc
          |>.differentiableAt (by simp))
        (radialJet_hasDerivAt (freeU_contDiff F) (controls c p.2) p)
      intro y hy'
      exact (physical_field_values c hsep (p := (y, p.2)) hy' heta).1
    · apply derivative_eq_on_interval (by norm_num : (-8 : ℝ) < -5) hy
        (((physicalE_smoothAt (c.profiles hsep) hp (mul_pos c.radius_pos (exp_pos _))).comp p.1 hc).differentiableAt (by simp))
        (radialJet_hasDerivAt (freeE_contDiff F) (controls c p.2) p)
      intro y hy'
      exact (physical_field_values c hsep (p := (y, p.2)) hy' heta).2
  obtain ⟨ha, hb⟩ := physical_log_shears (c.profiles hsep) c.radius_pos p hp (show (c.profiles hsep).f (chart c.radius p) ≠ 0 by
      intro hz
      change 0 < sqrt (2 * (chart c.radius p).1) * (c.profiles hsep).f (chart c.radius p) at hA
      simp [hz, mul_zero, lt_self_iff_false] at hA)
  rw [hd.2, he] at ha
  rw [hd.1, he] at hb
  refine ⟨ha.trans ?_, hb⟩
  rw [he] at hA
  dsimp [familyA, radialNumerator]
  field_simp [hA.ne']

theorem physical_projection {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) hsep
    {p} (hy : p.1 ∈ Icc (-8) (-5)) (heta : p.2 ∈ ReferencePath.parameterInterval)
    (hs : NominalProfile.SmallDebt F c.debt p.2) :
    ActivationContinuation.projection
        (ReferenceBounds.p1 (c.profiles hsep) F.data.h (chart c.radius p))
        (ReferenceBounds.p2 (c.profiles hsep) F.data.h (chart c.radius p))
        (ActivationContinuation.shearA (c.profiles hsep) (chart c.radius p))
        (ActivationContinuation.shearB (c.profiles hsep) (chart c.radius p)) =
      c.radius * familyProjection F (controls c p.2, p) := by
  obtain ⟨ha, hb⟩ := physical_shears c hsep hy heta hs
  obtain ⟨hp, hq⟩ : ReferenceBounds.p1 (c.profiles hsep) F.data.h (chart c.radius p) =
        c.radius * familyP1 F (controls c p.2, p) ∧
      ReferenceBounds.p2 (c.profiles hsep) F.data.h (chart c.radius p) =
        c.radius * familyP2 F (controls c p.2, p) := by
    obtain ⟨hQ, hN⟩ : (c.profiles hsep).angularLag F.data.h (chart c.radius p) = familyQ F (controls c p.2, p) ∧
        (c.profiles hsep).axialLag F.data.h (chart c.radius p) = familyN F (controls c p.2, p) := by
      have hp := chart_mem c heta hs
      have hX : 0 < (chart c.radius p).1 := mul_pos c.radius_pos (exp_pos _)
      obtain ⟨hU, hE⟩ := physical_field_values c hsep hy heta
      obtain ⟨hM, hI, hJ, hS, hPi⟩ := physical_stock_values c hsep hy heta hs
      obtain ⟨hM', hI', hJ', hS', hB⟩ := physical_stock_parameters c hsep hy heta hs
      have hw : (c.profiles hsep).W F.data.h (chart c.radius p) = familyW F (controls c p.2, p) := by
        have hw := ActivationStocks.profile_massFlux (c.profiles hsep) F.data.h (chart_mem c heta hs)
        rw [((physical_stock_values c hsep hy heta hs).1), ((physical_stock_parameters c hsep hy heta hs).1)] at hw
        dsimp [ActivationStocks.massFlux, chart, NaturalAxisData.D, NaturalAxisData.d] at hw
        dsimp [familyW, axialExponent, coordinateFactor]
        apply (eq_div_iff (exp_ne_zero p.1)).2
        apply (mul_left_cancel₀ c.radius_pos.ne')
        dsimp [chart]
        linarith [hw]
      have he : 0 < value (freeE F) (controls c p.2, p) := by
        rw [← hE, c.profiles_E hsep hX]
        exact c.E_positive hsep hX heta hs
      have hA := (fun {D : ProfileHistories.RadialDomain}
       P {R : ℝ} (hR : 0 < R) ↦ show (chart R p).1 * P.H (chart R p) =
       angularScale R * (exp (3 * p.1 / 2) * P.E (chart R p)) by
          rw [(show P.H (chart R p) = sqrt (2 * (R * exp p.1)) * P.E (chart R p) by
              dsimp [ProfileHistories.Profiles.H, ProfileHistories.Profiles.E, chart]
              rw [← mul_assoc (sqrt (2 * (R * exp p.1)))
                (sqrt (2 * (R * exp p.1))),
                mul_self_sqrt (by positivity : 0 ≤ 2 * (R * Real.exp p.1))]), sqrt_chart hR, (show exp (3 * p.1 / 2) = exp p.1 * exp (p.1 / 2) by
              rw [← exp_add]
              congr 1
              ring), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          dsimp [chart, angularScale]
          ring) (c.profiles hsep) c.radius_pos
      rw [hE] at hA
      constructor
      · rw [(c.profiles hsep).angularLag_integrated F.data.h hp hX.ne' (show (c.profiles hsep).H (chart c.radius p) ≠ 0 by
          intro hz
          rw [hz, mul_zero] at hA
          exact (ne_of_gt (mul_pos (angularScale_pos c.radius_pos) (mul_pos (exp_pos _) he))) hA.symm),
          hw, hI, hJ, hI', hJ', hA]
        dsimp [chart, familyQ, angularNumerator]
        field_simp [he.ne', (angularScale_pos c.radius_pos).ne', exp_ne_zero]
      · grind [(c.profiles hsep).axialLag_integrated F.data.h hp hX, chart, familyN, exp_ne_zero]
    constructor
    · grind [ReferenceBounds.p1, chart, familyP1]
    · grind [ReferenceBounds.p2, ReferenceBounds.ns, ((physical_field_values c hsep hy heta).2), chart, familyP2, physical_field_values]
  rw [ha, hb, hp, hq]
  dsimp [familyProjection, ActivationContinuation.projection]
  ring

attribute [local simp] observations

/-- Actual relaxed cone on the complete closed physical restore/repair
annulus, with a tolerance and radius floor depending only on `F`. -/
theorem exists_repair_cone F :
    ∃ delta R0, 0 < delta ∧ 0 < R0 ∧
      ∀ (A : NominalProfile.AxisStage F) (c : NominalProfile.Controls A)
        (hsep : c.separation ≤ exp (-8)),
        JetBounds.FiniteJetBound 1 (endpointError c) (Icc (-1) 1) delta →
        JetBounds.FiniteJetBound 1 (NominalProfile.resetCoefficients F c.debt) (Icc (-1) 1) delta →
        R0 ≤ c.radius → ∀ p : Point,
          p.1 ∈ Icc (c.radius * exp (-8)) (c.radius * exp (-5)) →
          p.2 ∈ Icc (-1) 1 → NominalProfile.SmallDebt F c.debt p.2 →
            ActivationContinuation.IsRelaxed (c.profiles hsep) F.data.h p := by
  obtain ⟨delta, R0, hd, hR0, hb⟩ : ∃ delta R0, 0 < delta ∧ 0 < R0 ∧
      ∀ (A : NominalProfile.AxisStage F) (c : NominalProfile.Controls A)
        (hsep : c.separation ≤ exp (-8)),
        JetBounds.FiniteJetBound 1 (endpointError c) (Icc (-1) 1) delta →
        JetBounds.FiniteJetBound 1 (NominalProfile.resetCoefficients F c.debt) (Icc (-1) 1) delta →
        R0 ≤ c.radius → ∀ p ∈ window, NominalProfile.SmallDebt F c.debt p.2 →
          ActivationContinuation.IsRelaxed (c.profiles hsep) F.data.h (chart c.radius p) := by
    by_cases hh : F.data.h ≤ 1 / 100
    · obtain ⟨delta, hD, hm⟩ := (fun F (hh : F.data.h ≤ 1 / 100) ↦ show ∃ delta, 0 < delta ∧ ∀ v, ‖v‖ ≤ delta → ∀ p ∈ window,
          3 / 5 ≤ familyA F (v, p) ∧ familySpeed F (v, p) ≤ 1 ∧
            exp (-8) / 2 ≤ familyProjection F (v, p) by
        obtain ⟨r, L, hr, hL, hb⟩ := (show ∃ r L, 0 < r ∧ 0 ≤ L ∧ ∀ v, ‖v‖ ≤ r → ∀ p ∈ window,
         (v, p) ∈ regular F ∧ ‖observations F (v, p) - observations F (0, p)‖ ≤ L * ‖v‖ by
            apply HeatSwitchCone.compact_control_estimate (isCompact_Icc.prod isCompact_Icc)
              ((convex_Icc _ _).prod (convex_Icc _ _)) (regular_isOpen F)
            · rintro ⟨v, p⟩ ⟨hv, hp⟩
              have hv' : v = 0 := hv
              subst v
              exact zero_regular F hp
            · exact observations_contDiffOn F)
        let m := min (1 / 5 : ℝ) (exp (-8) / 2)
        let delta := min r (m / (L + 1))
        refine ⟨delta, (lt_min hr (div_pos (lt_min (by norm_num) (by positivity) : 0 < m) (by linarith)) : 0 < delta), ?_⟩
        intro v hv p hp
        have hA (i : Fin 22) : |observations F (v, p) i - observations F (0, p) i| ≤ m := (norm_le_pi_norm (observations F (v, p) - observations F (0, p)) i).trans (((hb v (hv.trans (min_le_left _ _)) p hp).2).trans (show L * ‖v‖ ≤ m by
              have hd := (le_div_iff₀ (by linarith : 0 < L + 1)).1 (hv.trans (min_le_right _ _))
              linarith [norm_nonneg v]))
        have hm1 : m ≤ 1 / 5 := min_le_left _ _
        have hm2 : m ≤ exp (-8) / 2 := min_le_right _ _
        refine ⟨?_, ?_, ?_⟩
        · linarith [(abs_le.1 (show |familyA F (v, p) - 4 / 5| ≤ m by simpa [familyA_zero] using hA 18)).1]
        · linarith [(abs_le.1 (show |familySpeed F (v, p) - 4 / 5| ≤ m by simpa [(fun F p ↦ show familySpeed F (0, p) = 4 / 5 by simp [familySpeed, ActivationContinuation.shearSize, familyA_zero, familyB_zero])] using hA 20)).2]
        · linarith [(abs_le.1 (show |familyProjection F (v, p) - familyProjection F (0, p)| ≤ m by simpa using hA 21)).1, (fun F (hh : F.data.h ≤ 1 / 100)
            {p : Point} (hp : p ∈ window) ↦ show exp (-8) ≤ familyProjection F (0, p) by
            have hy : p.1 ≤ 0 := hp.1.2.trans (by norm_num)
            have hL := OutgoingEntranceCone.natural_L_bounds F.data.h_pos.le hh (abs_le.2 hp.2)
            rw [(fun {p : Point} (hp : p.1 ≤ 0) ↦ show familyProjection F (0, p) =
             exp p.1 * OutgoingHistories.Qs F.reset F.amp p / NaturalAxisData.L F.data.h p.2 by
                simp [familyProjection, ActivationContinuation.projection, familyB_zero, zero_div,
                  mul_zero, add_zero, familyP1, familyQ_zero F hp]) hy]
            apply (le_div_iff₀ (by linarith : 0 < NaturalAxisData.L F.data.h p.2)).2
            calc
              exp (-8) * NaturalAxisData.L F.data.h p.2 ≤ exp (-8) := by
                simpa [mul_one] using mul_le_mul_of_nonneg_left hL.2 (exp_pos (-8)).le
              _ ≤ exp p.1 := exp_le_exp.2 hp.1.1
              _ ≤ exp p.1 * OutgoingHistories.Qs F.reset F.amp p :=
                le_mul_of_one_le_right (exp_pos _).le (show 1 ≤ OutgoingHistories.Qs F.reset F.amp p by
                    rw [OutgoingEntranceCone.canonical_Qs_ideal F.reset F.amp_contDiff hy]
                    exact OutgoingEntranceCone.idealAngularLag_lower F.data.h_pos.le hh (abs_le.2 hp.2))) F hh hp]) F hh
      refine ⟨delta, 6 / exp (-8), hD, by positivity, ?_⟩
      intro A c hsep hG hc hR p hp hs
      have hB := NominalProfile.physical_band_in_parameterInterval hp.2
      have hb := hm _ (controls_norm c hG hc hp.2) p hp
      obtain ⟨ha, hbb⟩ := physical_shears c hsep hp.1 hB hs
      have hE : 6 ≤ c.radius * exp (-8) :=
        (div_le_iff₀ (exp_pos (-8))).1 hR
      have hC : 2 < ActivationContinuation.projection
          (ReferenceBounds.p1 (c.profiles hsep) F.data.h (chart c.radius p))
          (ReferenceBounds.p2 (c.profiles hsep) F.data.h (chart c.radius p))
          (ActivationContinuation.shearA (c.profiles hsep) (chart c.radius p))
          (ActivationContinuation.shearB (c.profiles hsep) (chart c.radius p)) := by
        rw [physical_projection c hsep hp.1 hB hs]
        have hl := mul_le_mul_of_nonneg_left hb.2.2 c.radius_pos.le
        linarith
      refine ⟨?_, hC, ConeAlgebra.relaxed_cone_of_le_two hC ((show ActivationContinuation.shearSize
          (ActivationContinuation.shearA (c.profiles hsep) (chart c.radius p))
          (ActivationContinuation.shearB (c.profiles hsep) (chart c.radius p)) ≤ 1 by
          rw [ha, hbb]
          exact hb.2.1).trans (by norm_num))⟩
      rw [ha]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) hb.1
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
      intro A
      exact False.elim (hh (by linarith [A.small.h_le]))
  refine ⟨delta, R0, hd, hR0, ?_⟩
  intro A c hsep hG hc hR p hp hB hs
  have hxR : 0 < p.1 / c.radius := div_pos ((mul_pos c.radius_pos (exp_pos (-8))).trans_le hp.1 : 0 < p.1) c.radius_pos
  have hh := hb A c hsep hG hc hR (log (p.1 / c.radius), p.2) ⟨(show log (p.1 / c.radius) ∈ Icc (-8) (-5) by
      constructor
      · simpa [log_exp] using log_le_log (exp_pos (-8)) ((le_div_iff₀ c.radius_pos).2 (by linarith [hp.1]) : exp (-8) ≤ p.1 / c.radius)
      · simpa [log_exp] using log_le_log hxR ((div_le_iff₀ c.radius_pos).2 (by linarith [hp.2]) : p.1 / c.radius ≤ exp (-5))), hB⟩ hs
  rwa [(show chart c.radius (log (p.1 / c.radius), p.2) = p by
      apply Prod.ext
      · grind [chart, exp_log hxR, exp_log]
      · rfl)] at hh

end NavierStokes.RepairConeBounds
