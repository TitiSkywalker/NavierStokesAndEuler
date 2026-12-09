module

public import NavierStokes.NominalProfile
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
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
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.ActivationContinuation
open Real

@[expose] public section

/-!
# Quantitative bounds for the actual five-row matching debt

The vanishing rescaled prefix and the drift of the held axial endpoint are
estimated separately.  All parameter derivatives below are actual derivatives
of the constructed fields and their moment integrals.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.MatchingDebtBounds
open scoped Topology ContDiff BigOperators

abbrev Point := ℝ × ℝ
abbrev Field := Point → ℝ
abbrev Debt := FiveProfileMoments.Debt

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-! ## Smooth extensions which preserve the entire parameter germ

The incoming fields are smooth on their natural open strip.  These explicit
retractions allow the global smooth integral estimates to be used without
assuming a global extension as additional data.
-/

noncomputable def parameterClamp (eta : ℝ) : ℝ :=
  eta * (1 - OutgoingSchedule.sigma (20 * (eta ^ 2 - 1) - 1))

theorem parameterClamp_smooth : ContDiff ℝ ∞ parameterClamp :=
  contDiff_id.mul (contDiff_const.sub (OutgoingSchedule.sigma_contDiff.comp
    ((contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).sub contDiff_const)))

theorem parameterClamp_mem eta : parameterClamp eta ∈ ReferencePath.parameterInterval := by
  have hs0 := OutgoingSchedule.sigma_nonneg (20 * (eta ^ 2 - 1) - 1)
  have hs1 := OutgoingSchedule.sigma_le_one (20 * (eta ^ 2 - 1) - 1)
  simpa only [ReferencePath.parameterInterval, NaturalAxisCoefficients.window, mem_Ioo,
    neg_div] using abs_lt.1 (show |parameterClamp eta| < 11 / 10 by
        by_cases h : eta ^ 2 < 11 / 10
        · have he : |eta| < 11 / 10 := by
                nlinarith [sq_abs eta, abs_nonneg eta]
          calc
            |parameterClamp eta| = |eta| * (1 - OutgoingSchedule.sigma (20 * (eta ^ 2 - 1) - 1)) := by
              rw [parameterClamp, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1)]
            _ ≤ |eta| := mul_le_of_le_one_right (abs_nonneg eta) (by linarith)
            _ < 11 / 10 := he
        · have hs := OutgoingSchedule.sigma_one (show 1 ≤ 20 * (eta ^ 2 - 1) - 1 by linarith)
          simp only [parameterClamp, hs, sub_self, mul_zero]
          norm_num)

theorem parameterClamp_eventuallyEq {eta} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    parameterClamp =ᶠ[𝓝 eta] id := by
  have hs : eta ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one eta).2 (abs_le.2 hη)
  filter_upwards [((continuousAt_id.pow 2).eventually (Iio_mem_nhds (by linarith : eta ^ 2 < 21 / 20)) : {x | x ^ 2 < 21 / 20} ∈ 𝓝 eta)] with x hx
  exact (fun {eta : ℝ} (h : eta ^ 2 ≤ 21 / 20) ↦ show parameterClamp eta = eta by simp [parameterClamp, OutgoingSchedule.sigma_zero (by linarith : 20 * (eta ^ 2 - 1) - 1 ≤ 0)]) hx.le

noncomputable def radialClamp (scale X : ℝ) : ℝ :=
  X * OutgoingSchedule.sigma (scale * X + 2)

theorem radialClamp_eq {scale X} (hscale : 0 < scale) (hX : 0 ≤ X) :
    radialClamp scale X = X := by
  simp [radialClamp, OutgoingSchedule.sigma_one (show 1 ≤ scale * X + 2 by
    linarith [mul_nonneg hscale.le hX])]

theorem radialClamp_mem {scale} (hscale : 0 < scale) X :
    -20 < scale * radialClamp scale X := by
  have hs0 := OutgoingSchedule.sigma_nonneg (scale * X + 2)
  have hs1 := OutgoingSchedule.sigma_le_one (scale * X + 2)
  by_cases h : scale * X + 2 ≤ 0
  · simp [radialClamp, OutgoingSchedule.sigma_zero h]
  · by_cases hX : 0 ≤ X
    · rw [radialClamp_eq hscale hX]
      linarith [mul_nonneg hscale.le hX]
    · have hXn : X ≤ 0 := (lt_of_not_ge hX).le
      have hm : scale * X ≤ scale * X * OutgoingSchedule.sigma (scale * X + 2) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hscale.le hXn]
      dsimp [radialClamp]
      linarith

noncomputable def strip (scale : ℝ) : Set Point :=
  {p | -20 < scale * p.1 ∧ p.2 ∈ ReferencePath.parameterInterval}

theorem strip_open scale : IsOpen (strip scale) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
    (ReferencePath.parameterInterval_open.preimage continuous_snd)

noncomputable def extendParameter (g : ℝ → ℝ) (eta : ℝ) : ℝ := g (parameterClamp eta)

noncomputable def extendField (scale : ℝ) (f : Field) (p : Point) : ℝ :=
  f (radialClamp scale p.1, parameterClamp p.2)

theorem extendParameter_smooth {g}
    (hg : ContDiffOn ℝ ∞ g ReferencePath.parameterInterval) :
    ContDiff ℝ ∞ (extendParameter g) := by
  apply contDiff_iff_contDiffAt.2
  intro eta
  exact (hg.contDiffAt (ReferencePath.parameterInterval_open.mem_nhds (parameterClamp_mem eta))).comp
    eta parameterClamp_smooth.contDiffAt

theorem extendField_smooth {scale} (hscale : 0 < scale) {f : Field}
    (hf : ContDiffOn ℝ ∞ f (strip scale)) : ContDiff ℝ ∞ (extendField scale f) := by
  apply contDiff_iff_contDiffAt.2
  intro p
  exact (hf.contDiffAt ((strip_open scale).mem_nhds
    ⟨radialClamp_mem hscale p.1, parameterClamp_mem p.2⟩)).comp p
      ((((contDiff_id.mul (OutgoingSchedule.sigma_contDiff.comp
          ((contDiff_const.mul contDiff_id).add contDiff_const)) : ContDiff ℝ ∞ (radialClamp scale))).contDiffAt.comp p contDiffAt_fst).prodMk
        (parameterClamp_smooth.contDiffAt.comp p contDiffAt_snd))

theorem extendParameter_eventuallyEq {eta} (hη : eta ∈ Icc (-1 : ℝ) 1)
    g : extendParameter g =ᶠ[𝓝 eta] g :=
  (parameterClamp_eventuallyEq hη).fun_comp g

theorem extendField_slice_eventuallyEq {scale X eta} (hscale : 0 < scale)
    (hX : 0 ≤ X) (hη : eta ∈ Icc (-1 : ℝ) 1) f :
    (fun e => extendField scale f (X, e)) =ᶠ[𝓝 eta] (fun e => f (X, e)) := by
  filter_upwards [parameterClamp_eventuallyEq hη] with e he
  simp [extendField, radialClamp_eq hscale hX, he, id_eq]

/-! ## The actual five-row vector and its jets -/

noncomputable def resetVector (R r b : ℝ) (u f : Field) (Gi A : ℝ → ℝ)
    (eta : ℝ) : Debt :=
  ![ShapeTransition.resetDebtM u Gi r b eta,
    ShapeTransition.resetDebtI R f A r eta,
    ShapeTransition.resetDebtJ R u f Gi A r b eta,
    ShapeTransition.resetDebtS R u f Gi A r b eta,
    ShapeTransition.resetDebtP R f A r eta]

theorem resetVector_smooth {R r b} (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b)
    {u f : Field} {Gi A} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (resetVector R r b u f Gi A) := by
  obtain ⟨huM, huI, huJ, huS, huP⟩ := ShapeTransition.rows_contDiff hR hr.le hu hf
  obtain ⟨hiM, hiI, hiJ, hiS, hiP⟩ := ShapeTransition.ideal_rows_contDiff r (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun e : ℝ => 4 * e)) hA
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact (huM.sub hiM).add ((ShapeTransition.smooth_parameter_interval hrb
      (fun x hx e => (ShapeTransition.restore_local_smooth hGi hA (hr.trans_le hx.1) e).1)).1 : ContDiff ℝ ∞ (ShapeTransition.restoreDebtM Gi r b))
  · exact huI.sub hiI
  · exact (huJ.sub hiJ).add ((ShapeTransition.smooth_parameter_interval hrb
      (fun x hx e => (ShapeTransition.restore_local_smooth hGi hA (hr.trans_le hx.1) e).2.1)).1 : ContDiff ℝ ∞ (ShapeTransition.restoreDebtJ Gi A r b))
  · exact (huS.sub hiS).add ((ShapeTransition.smooth_parameter_interval hrb
      (fun x hx e => (ShapeTransition.restore_local_smooth hGi hA (hr.trans_le hx.1) e).2.2)).1 : ContDiff ℝ ∞ (ShapeTransition.restoreDebtS Gi r b))
  · exact huP.sub hiP

section ActualFields

variable {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A)

noncomputable def extendedU : Field :=
  ShapeTransition.scaledFamily c.radius (extendField A.scale c.seedU)

noncomputable def extendedF : Field :=
  ShapeTransition.scaledFamily c.radius (ShapeTransition.shapeField NominalProfile.Xi c.shapeTime
    (extendParameter c.initialShape) (extendField A.scale c.seedF))

noncomputable def extendedDebt : ℝ → Debt :=
  resetVector c.radius c.separation NominalProfile.matchFraction (extendedU c) (extendedF c)
    (extendParameter c.initialAxial) (NominalProfile.idealAmplitude F)

theorem extendedU_smooth : ContDiff ℝ ∞ (extendedU c) :=
  ShapeTransition.scaledFamily_contDiff c.radius (extendField_smooth A.scale_pos c.seedU_smooth)

theorem extendedF_smooth : ContDiff ℝ ∞ (extendedF c) :=
  ShapeTransition.scaledFamily_contDiff c.radius
    (ShapeTransition.shapeField_contDiff NominalProfile.Xi_pos c.shapeTime_pos
      (extendParameter_smooth c.initialShape_smooth) (extendField_smooth A.scale_pos c.seedF_smooth))

theorem extendedDebt_smooth (hsep : c.separation ≤ exp (-8)) :
    ContDiff ℝ ∞ (extendedDebt c) := resetVector_smooth c.radius_pos.le c.separation_pos
    (hsep.trans (exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -5)))
    (extendedU_smooth c) (extendedF_smooth c) (extendParameter_smooth c.initialAxial_smooth)
    (NominalProfile.idealAmplitude_smooth F)

theorem extendedDebt_eventuallyEq {eta} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    extendedDebt c =ᶠ[𝓝 eta] c.manuscriptDebt := by
  filter_upwards [parameterClamp_eventuallyEq hη] with e he
  change resetVector _ _ _ _ _ _ _ e = resetVector _ _ _ _ _ _ _ e
  apply (fun {R r b eta : ℝ} (hr : 0 ≤ r)
      {u₁ u₂ f₁ f₂ : Field} {Gi₁ Gi₂ A : ℝ → ℝ}
      (hu : ∀ x ∈ Icc (0 : ℝ) r, u₁ (x, eta) = u₂ (x, eta))
      (hf : ∀ x ∈ Icc (0 : ℝ) r, f₁ (x, eta) = f₂ (x, eta))
      (hG : Gi₁ eta = Gi₂ eta) ↦ show resetVector R r b u₁ f₁ Gi₁ A eta = resetVector R r b u₂ f₂ Gi₂ A eta by
      have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r) :
          ShapeTransition.scaledE R f₁ (x, eta) = ShapeTransition.scaledE R f₂ (x, eta) := by
        simp [ShapeTransition.scaledE, hf x hx]
      simp [resetVector, ShapeTransition.resetDebtM, ShapeTransition.resetDebtI,
        ShapeTransition.resetDebtJ, ShapeTransition.resetDebtS, ShapeTransition.resetDebtP,
        (show ShapeTransition.rowM u₁ r eta = ShapeTransition.rowM u₂ r eta by
            apply intervalIntegral.integral_congr
            intro x hx
            exact hu x (by simpa [uIcc_of_le hr] using hx)), (show ShapeTransition.rowI R f₁ r eta = ShapeTransition.rowI R f₂ r eta by
            apply intervalIntegral.integral_congr
            intro x hx
            simp [he x (by simpa [uIcc_of_le hr] using hx)]), (show ShapeTransition.rowJ R u₁ f₁ r eta = ShapeTransition.rowJ R u₂ f₂ r eta by
            apply intervalIntegral.integral_congr
            intro x hx
            have hx' : x ∈ Icc (0 : ℝ) r := by simpa [uIcc_of_le hr] using hx
            simp [hu x hx', he x hx']), (show ShapeTransition.rowS R u₁ f₁ r eta = ShapeTransition.rowS R u₂ f₂ r eta by
            apply intervalIntegral.integral_congr
            intro x hx
            have hx' : x ∈ Icc (0 : ℝ) r := by simpa [uIcc_of_le hr] using hx
            simp [hu x hx', he x hx']), (show ShapeTransition.rowP R f₁ r eta = ShapeTransition.rowP R f₂ r eta by
            apply intervalIntegral.integral_congr
            intro x hx
            simp [he x (by simpa [uIcc_of_le hr] using hx)]), (show ShapeTransition.restoreDebtM Gi₁ r b eta = ShapeTransition.restoreDebtM Gi₂ r b eta by simp [ShapeTransition.restoreDebtM, ShapeTransition.restoreDefect, ShapeTransition.restore, hG]), (show ShapeTransition.restoreDebtJ Gi₁ A r b eta = ShapeTransition.restoreDebtJ Gi₂ A r b eta by
            simp [ShapeTransition.restoreDebtJ, ShapeTransition.restoreDensityJ,
              ShapeTransition.restoreDefect, ShapeTransition.restore, hG]), (show ShapeTransition.restoreDebtS Gi₁ r b eta = ShapeTransition.restoreDebtS Gi₂ r b eta by
            simp [ShapeTransition.restoreDebtS, ShapeTransition.restoreDensityS,
              ShapeTransition.restoreDefect, ShapeTransition.restore, hG])]) c.separation_pos.le
  · intro x hx
    simp [extendedU, ShapeTransition.scaledFamily, extendField,
      NominalProfile.Controls.rawU, radialClamp_eq A.scale_pos (mul_nonneg c.radius_pos.le hx.1), he, id_eq]
  · intro x hx
    simp [extendedF, ShapeTransition.scaledFamily, ShapeTransition.shapeField,
      extendField, extendParameter, NominalProfile.Controls.rawF, NominalProfile.Controls.shapedF,
      radialClamp_eq A.scale_pos (mul_nonneg c.radius_pos.le hx.1), he, id_eq]
  · simp [extendParameter, he, id_eq]

theorem debt_eventuallyEq_negative_extended (hsep : c.separation ≤ exp (-8))
    {eta} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    c.debt =ᶠ[𝓝 eta] (-extendedDebt c ·) := by
  filter_upwards [extendedDebt_eventuallyEq c hη,
    ReferencePath.parameterInterval_open.mem_nhds
      (NaturalAxisCoefficients.original_interval_interior hη)] with e he heJ
  rw [c.debt_eq_negative_manuscriptDebt hsep heJ, he]

/-- Bounds on actual seed fields, before the shape modification or any
moment integration.  They are supplied below by `ordered_seed_bounds`. -/
structure SeedJets (N : ℕ) (B K BJ : ℝ) : Prop where
  axial : ∀ X, 0 ≤ X → ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (fun e => c.seedU (X, e)) eta| ≤ B
  angular : ∀ X, 0 ≤ X → ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (fun e => c.seedF (X, e)) eta| ≤ K / A.normalization
  logarithm : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n c.initialShape eta| ≤ BJ

theorem radius_mul_separation : c.radius * c.separation = NominalProfile.Xi * exp c.shapeTime :=
  ShapeTransition.resetRadius_mul_separation _ _ _ _
    (mul_pos A.normalization_pos F.data.core.P_pos).ne'

theorem extendedU_jets {N} {B K BJ} (hj : SeedJets c N B K BJ)
    {eta x} (hη : eta ∈ Icc (-1 : ℝ) 1) (hx : 0 ≤ x) {n} (hn : n ≤ N) :
    |iteratedDeriv n (fun e => extendedU c (x, e)) eta| ≤ B := by
  change |iteratedDeriv n (fun e => extendField A.scale c.seedU (c.radius * x, e)) eta| ≤ B
  rw [(extendField_slice_eventuallyEq A.scale_pos (mul_nonneg c.radius_pos.le hx) hη c.seedU).iteratedDeriv_eq n]
  exact hj.axial _ (mul_nonneg c.radius_pos.le hx) eta hη n hn

theorem extendedF_jets {N} {B K BJ} (hj : SeedJets c N B K BJ)
    (hBJ : 1 ≤ BJ) (hK : 0 ≤ K)
    (hshape : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n ShapeTransition.logShape eta| ≤ BJ)
    {eta x} (hη : eta ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) c.separation)
    {n} (hn : n ≤ N) :
    |iteratedDeriv n (fun e => extendedF c (x, e)) eta| ≤
      ShapeTransition.shapeJetConstant N NominalProfile.Xi c.shapeTime BJ K / A.normalization := by
  have hx0 := mul_nonneg c.radius_pos.le hx.1
  have hxL : c.radius * x ≤ NominalProfile.Xi * exp c.shapeTime := by
    rw [← radius_mul_separation c]
    exact mul_le_mul_of_nonneg_left hx.2 c.radius_pos.le
  change |iteratedDeriv n (fun e => ShapeTransition.shapeField NominalProfile.Xi c.shapeTime
    (extendParameter c.initialShape) (extendField A.scale c.seedF) (c.radius * x, e)) eta| ≤ _
  apply ShapeTransition.shapeField_jets_uniform NominalProfile.Xi_pos A.normalization_pos
    c.shapeTime_pos hx0 hxL (extendParameter_smooth c.initialShape_smooth) hBJ hK N eta _ _ _ _ n hn
  · intro _ k hk
    rw [(extendField_slice_eventuallyEq A.scale_pos hx0 hη c.seedF).iteratedDeriv_eq k]
    exact hj.angular _ hx0 eta hη k hk
  · intro hX e
    simp only [extendField, radialClamp_eq A.scale_pos hx0, extendParameter]
    exact c.seedF_held hX (parameterClamp_mem e)
  · intro k hk
    rw [(extendParameter_eventuallyEq hη c.initialShape).iteratedDeriv_eq k]
    exact hj.logarithm eta hη k hk
  · exact hshape eta hη

theorem extendedDebt_bound {N} {B K BJ BG KA delta}
    (hj : SeedJets c N B K BJ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hBJ : 1 ≤ BJ)
    (hBG : 0 ≤ BG) (hKA : 0 ≤ KA) (hd : 0 ≤ delta) (hC : 1 ≤ A.normalization)
    (hsep : c.separation ≤ exp (-8))
    (hshape : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n ShapeTransition.logShape eta| ≤ BJ)
    (hG : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (fun e => 4 * e) eta| ≤ BG)
    (hA : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (NominalProfile.idealAmplitude F) eta| ≤ KA)
    (hdef : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
      |iteratedDeriv n (fun e => c.initialAxial e - 4 * e) eta| ≤ delta)
    {n} (hn : n ≤ N) {eta} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedFDeriv ℝ n (extendedDebt c) eta‖ ≤
      ShapeTransition.vanishingDebtBound n B
        (ShapeTransition.shapeJetConstant N NominalProfile.Xi c.shapeTime BJ K)
        (NominalProfile.Xi * exp c.shapeTime) BG KA c.separation A.normalization +
      ShapeTransition.restorationBound n BG KA delta := by
  have hrb : c.separation ≤ NominalProfile.matchFraction :=
    hsep.trans (exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -5))
  apply ((fun {R r b : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b)
      {u f : Field} {Gi A : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
      (hGi : ContDiff ℝ ∞ Gi) (hA : ContDiff ℝ ∞ A) n eta ↦ show ‖iteratedFDeriv ℝ n (resetVector R r b u f Gi A) eta‖ ≤
        ShapeTransition.resetDebtJetSize n R r b u f Gi A eta by
      have vector_jet_le_sum {d : ℝ → Debt} (hd : ContDiff ℝ ∞ d) :
       ‖iteratedFDeriv ℝ n d eta‖ ≤ ∑ i, |iteratedDeriv n (d · i) eta| := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).2
        intro i
        rw [norm_eq_abs, (fun {d : ℝ → Debt} hd
            n eta i ↦ show (iteratedDeriv n d eta) i = iteratedDeriv n (d · i) eta by
            have he := (ContinuousLinearMap.proj i : Debt →L[ℝ] ℝ).iteratedFDeriv_comp_left (x := eta)
              hd.contDiffAt (nat_le_infty n)
            have h := (congrArg (fun L => L (fun _ => (1 : ℝ))) he).symm
            simp [comp_def] at h
            exact h) hd]
        exact Finset.single_le_sum
          (f := fun i => |iteratedDeriv n (d · i) eta|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      convert! vector_jet_le_sum (resetVector_smooth hR hr hrb hu hf hGi hA) using 1
      simp [resetVector, ShapeTransition.resetDebtJetSize, Fin.sum_univ_succ, add_assoc]) c.radius_pos.le c.separation_pos hrb
    (extendedU_smooth c) (extendedF_smooth c) (extendParameter_smooth c.initialAxial_smooth)
    (NominalProfile.idealAmplitude_smooth F) n eta).trans
  apply ShapeTransition.resetDebtJetSize_bound c.radius_pos.le c.separation_pos hrb
    NominalProfile.matchFraction_lt_one.le (radius_mul_separation c) hB
    (ShapeTransition.shapeJetConstant_nonneg N (zero_le_one.trans hBJ) hK) hC hBG hKA hd
    (extendedU_smooth c) (extendedF_smooth c) (extendParameter_smooth c.initialAxial_smooth)
    (NominalProfile.idealAmplitude_smooth F) n eta
  · intro x hx k hk
    exact extendedU_jets c hj hη hx.1.le (hk.trans hn)
  · intro x hx k hk
    exact extendedF_jets c hj hBJ hK hshape hη ⟨hx.1.le, hx.2⟩ (hk.trans hn)
  · exact fun k hk => hG eta hη k (hk.trans hn)
  · exact fun k hk => hA eta hη k (hk.trans hn)
  · intro k hk
    have he : (fun e => extendParameter c.initialAxial e - 4 * e) =ᶠ[𝓝 eta]
        (fun e => c.initialAxial e - 4 * e) :=
      (extendParameter_eventuallyEq hη c.initialAxial).sub EventuallyEq.rfl
    rw [he.iteratedDeriv_eq k]
    exact hdef eta hη k (hk.trans hn)

end ActualFields

/-! ## A finite-order budget, with separate vanishing and drift terms -/

noncomputable def vanishingSum (N : ℕ) (B K L BG KA T P C : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    |ShapeTransition.vanishingDebtBound n B K L BG KA (ShapeTransition.separation T C P) C|

theorem vanishingSum_nonneg N B K L BG KA T P C :
    0 ≤ vanishingSum N B K L BG KA T P C :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

noncomputable def driftFactor (N : ℕ) (BG KA : ℝ) : ℝ :=
  1 + 2 * (2 ^ N * KA) + 2 ^ N * (1 + 2 * BG)

theorem driftFactor_pos N {BG KA} (hBG : 0 ≤ BG) (hKA : 0 ≤ KA) :
    0 < driftFactor N BG KA := by unfold driftFactor; positivity

theorem compact_scalar_jets {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) N :
    ∃ B, 1 ≤ B ∧ ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N, |iteratedDeriv n g eta| ≤ B := by
  obtain ⟨B, hB, hb⟩ := FiveProfileMoments.compact_global_jet_bound (Icc (-1 : ℝ) 1) isCompact_Icc hg N
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro eta hη n hn
  have h := hb n hn eta hη
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- These constants depend only on the already fixed outgoing witness and
the requested finite order.  In particular they precede `j`, `Λ`, and `C`. -/
structure FixedBounds (F : OutgoingProfile.Profile) (N : ℕ) where
  normalizer : ℝ
  normalizer_pos : 0 < normalizer
  normalize : ∀ d : ℝ → Debt, ContDiff ℝ ∞ d → ∀ D, 0 ≤ D →
    JetBounds.FiniteJetBound N d (Icc (-1 : ℝ) 1) D →
    JetBounds.FiniteJetBound N (NominalProfile.normalizedDebt F d) (Icc (-1 : ℝ) 1) (normalizer * D)
  axial : ℝ
  angular : ℝ
  logarithm : ℝ
  axial_one : 1 ≤ axial
  angular_one : 1 ≤ angular
  logarithm_one : 1 ≤ logarithm
  axial_jets : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (fun e => 4 * e) eta| ≤ axial
  angular_jets : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n (NominalProfile.idealAmplitude F) eta| ≤ angular
  logarithm_jets : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
    |iteratedDeriv n ShapeTransition.logShape eta| ≤ logarithm

theorem fixedBounds_exists F N : Nonempty (FixedBounds F N) := by
  obtain ⟨K, hK, hB⟩ := FiveProfileMoments.compact_normalizedDebt_jets
    (Icc (-1 : ℝ) 1) isCompact_Icc (NominalProfile.idealAmplitude_smooth F)
    NominalProfile.idealU_smooth (fun e => (NominalProfile.idealAmplitude_pos F e).ne') N
  obtain ⟨BG, hBG, hG⟩ := compact_scalar_jets (contDiff_const.mul contDiff_id :
    ContDiff ℝ ∞ (fun e : ℝ => 4 * e)) N
  obtain ⟨KA, hKA, hA⟩ := compact_scalar_jets (NominalProfile.idealAmplitude_smooth F) N
  obtain ⟨BJ, hBJ, hJ⟩ := compact_scalar_jets ShapeTransition.logShape_contDiff N
  exact ⟨⟨K, hK, hB, BG, KA, BJ, hBG, hKA, hBJ, hG, hA, hJ⟩⟩

noncomputable def fixedBounds (F : OutgoingProfile.Profile) (N : ℕ) : FixedBounds F N :=
  Classical.choice (fixedBounds_exists F N)

noncomputable def prefixBudget {F : OutgoingProfile.Profile} {N : ℕ} (q : FixedBounds F N)
    (B K BJ T C : ℝ) : ℝ :=
  vanishingSum N B (ShapeTransition.shapeJetConstant N NominalProfile.Xi T BJ K)
    (NominalProfile.Xi * exp T) q.axial q.angular T F.data.core.P C

theorem prefixBudget_nonneg {F} {N} (q : FixedBounds F N)
    B K BJ T C : 0 ≤ prefixBudget q B K BJ T C := vanishingSum_nonneg _ _ _ _ _ _ _ _ _

noncomputable def SmallControl {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (N : ℕ) (eps : ℝ) : Prop :=
  c.reference.SmallLogControl (Icc (-1 : ℝ) 1) N eps
    c.activationTime c.kappa c.axialWidth c.angularWidth

theorem SmallControl.mono {F} {A : NominalProfile.AxisStage F}
    {c : NominalProfile.Controls A} {N} {eps eps'}
    (hc : SmallControl c N eps) (he : eps ≤ eps') : SmallControl c N eps' :=
  TransitionRamp.StockReference.SmallLogControl.mono_tolerance c.reference hc he

theorem SmallControl.of_le {F} {A : NominalProfile.AxisStage F}
    {c : NominalProfile.Controls A} {N M} {eps}
    (hc : SmallControl c M eps) (hNM : N ≤ M) : SmallControl c N eps where
  finish_before := hc.finish_before
  axial_jets := fun y hy eta hη n hn => hc.axial_jets y hy eta hη n (hn.trans hNM)
  positive_log_jets := fun y hy eta hη n hn hn0 =>
    hc.positive_log_jets y hy eta hη n (hn.trans hNM) hn0
  log_value := hc.log_value

theorem actual_endpoint_drift {F} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) {N} {eps} (hc : SmallControl c N eps)
    {eta} (hη : eta ∈ Icc (-1 : ℝ) 1) {n} (hn : n ≤ N) :
    |iteratedDeriv n (fun e => c.initialAxial e - 4 * e) eta| ≤
      ReferenceJetBounds.jetConstant A.preparation.inputs.coefficients 0 n / A.scale + eps + |A.j| :=
  TransitionRamp.endpointU_four_eta_jet_bound A.preparation.inputs A.scale_pos A.small
    F.axisDatum_contDiff A.natural.profile c.referenceWidth_pos c.referenceWidth_small
    c.reference_before_big.le hc hn hη

noncomputable def driftBudget {F : OutgoingProfile.Profile} {N : ℕ}
    (q : FixedBounds F N) (rho : ℝ) : ℝ :=
  min 1 (rho / (4 * (q.normalizer * driftFactor N q.axial q.angular)))

theorem driftBudget_pos {F} {N}
    (q : FixedBounds F N) {rho} (hrho : 0 < rho) : 0 < driftBudget q rho := by
  have hd := driftFactor_pos N (zero_le_one.trans q.axial_one) (zero_le_one.trans q.angular_one)
  exact lt_min zero_lt_one (div_pos hrho (mul_pos (by norm_num) (mul_pos q.normalizer_pos hd)))

theorem driftBudget_le_one {F} {N}
    (q : FixedBounds F N) rho : driftBudget q rho ≤ 1 := min_le_left _ _

structure MatchingBounds {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
    (c : NominalProfile.Controls A) (N : ℕ) (rho : ℝ) : Prop where
  separation : c.separation < exp (-8)
  normalized_jets : ∀ n ≤ N, ∀ eta ∈ Icc (-1 : ℝ) 1,
    ‖iteratedFDeriv ℝ n (NominalProfile.normalizedDebt F c.debt) eta‖ < rho
  shape_slope : ∀ y, ∀ eta ∈ Icc (-1 : ℝ) 1,
    11 / 20 ≤ 1 / 2 + deriv (fun s => ShapeTransition.logProfile A.normalization c.shapeTime
      c.initialShape (s, eta)) y ∧
    1 / 2 + deriv (fun s => ShapeTransition.logProfile A.normalization c.shapeTime
      c.initialShape (s, eta)) y ≤ 13 / 20

theorem MatchingBounds.smallDebt {F} {A : NominalProfile.AxisStage F}
    {c : NominalProfile.Controls A} {N} {rho} (hb : MatchingBounds c N rho)
    (hr : rho ≤ NominalProfile.resetSolver.radius) {eta} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    NominalProfile.SmallDebt F c.debt eta := by
  have hh := hb.normalized_jets 0 (Nat.zero_le _) eta hη
  rw [norm_iteratedFDeriv_zero] at hh
  exact hh.trans_le hr

/-- Actual finite jets of the coefficients produced by the fixed nonlinear
inverse.  The constant depends only on the requested order and that inverse.
The debt hypothesis is fulfilled by the ordered construction below, with the
target chosen to be `tau^(N+1)`. -/
theorem resetCoefficients_jet_control N :
    ∃ K, 0 < K ∧ ∀ {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F},
      ∀ c : NominalProfile.Controls A, c.separation ≤ exp (-8) →
      ∀ tau, 0 < tau → tau ≤ min 1 (NominalProfile.resetSolver.radius / 2) →
      JetBounds.FiniteJetBound N (NominalProfile.normalizedDebt F c.debt)
        (Icc (-1 : ℝ) 1) (tau ^ (N + 1)) →
      JetBounds.FiniteJetBound N (NominalProfile.resetCoefficients F c.debt)
        (Icc (-1 : ℝ) 1) (K * tau) := by
  obtain ⟨K, hK, hA⟩ := FiveProfileMoments.smooth_solver_parameter_jets
    NominalProfile.resetSolver.radius_pos NominalProfile.resetSolver.bound_pos
    NominalProfile.resetSolver.smooth NominalProfile.resetSolver.norm_bound N
  refine ⟨K, hK, ?_⟩
  intro F A c hB tau hE hD hC n hn eta hη
  let f := NominalProfile.normalizedDebt F (-extendedDebt c ·)
  have he : NominalProfile.normalizedDebt F c.debt =ᶠ[𝓝 eta] f := by
    filter_upwards [debt_eventuallyEq_negative_extended c hB hη] with e he
    simp [f, NominalProfile.normalizedDebt, he]
  have hec : NominalProfile.resetCoefficients F c.debt =ᶠ[𝓝 eta]
      (NominalProfile.resetSolver.solve ∘ f) := he.fun_comp NominalProfile.resetSolver.solve
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hec.iteratedDeriv_eq n,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hA f (FiveProfileMoments.normalizedDebt_contDiff (NominalProfile.idealAmplitude_smooth F)
      NominalProfile.idealU_smooth (extendedDebt_smooth c hB).neg
      (fun e => (NominalProfile.idealAmplitude_pos F e).ne') : ContDiff ℝ ∞ f) tau eta hE hD (show ∀ k ≤ N, ‖iteratedFDeriv ℝ k f eta‖ ≤ tau ^ (N + 1) by
      intro k hk
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← he.iteratedDeriv_eq k,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hC k hk eta hη) n hn

/-- Ordered existence with the exact entrance profile produced by the actual
activation-continuation theorem.  The profile is chosen before the final
control order and tolerance.  The same controls retain the continuation cone,
the physical and logarithmic estimates, and the matching-debt bounds. -/
theorem exists_ordered_matching_continuation F N
    {rho} (hrho : 0 < rho) (hradius : rho ≤ NominalProfile.resetSolver.radius) :
    ∃ eps, 0 < eps ∧ eps ≤ 1 ∧
      ∀ j, |j| ≤ eps → ∀ hj,
      ∀ prep : NominalProfile.AxisPreparation F j,
      ∀ nu, 0 < nu →
      (∀ eta ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z F.data.h j F.axisDatum eta| ≤ nu →
        99 / 100 < NaturalAxisData.chi F.data.h j prep.sigma eta) →
      ∃ Λ0, 1 ≤ Λ0 ∧ ∀ Λ, ∀ hΛ, Λ0 ≤ Λ →
        ∃ T, ∃ hT, ∃ C0, 1 ≤ C0 ∧ ∀ C, C0 ≤ C →
          ∃ hΛlarge,
          ∃ hClarge,
          ∃ E,
          ∀ J, ∀ epsilon, 0 < epsilon →
            ∃ w : ActivationContinuation.ContinuationWitness E hΛ hj F.axisDatum_contDiff
              (max N J) (min eps epsilon),
              let A := NominalProfile.AxisStage.ofEntrance hj prep Λ C hΛlarge hClarge E
              let c := NominalProfile.Controls.ofContinuation A w T hT
              MatchingBounds c N rho ∧
                ∀ eta ∈ Icc (-1 : ℝ) 1, NominalProfile.SmallDebt F c.debt eta := by
  obtain ⟨eps, hN, hH, hO⟩ : ∃ eps, 0 < eps ∧ eps ≤ 1 ∧
      ∀ j, |j| ≤ eps → ∀ hj,
      ∀ prep : NominalProfile.AxisPreparation F j,
      ∃ Λ0, 1 ≤ Λ0 ∧ prep.scaleBound ≤ Λ0 ∧
        ∀ Λ, ∀ hΛlarge, Λ0 ≤ Λ →
        ∃ T, 0 < T ∧ ∃ C0, 1 ≤ C0 ∧
          NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C0 ∧
          ∀ C, ∀ hClarge,
          C0 ≤ C → ∀ E,
          ∀ c : NominalProfile.Controls (NominalProfile.AxisStage.ofEntrance hj prep Λ C hΛlarge hClarge E),
          c.shapeTime = T → SmallControl c N eps → MatchingBounds c N rho := by
    let q := fixedBounds F N
    let delta := driftBudget q rho
    have hd : 0 < delta := driftBudget_pos q hrho
    have hd1 : delta ≤ 1 := driftBudget_le_one q rho
    let eps := delta / 3
    have hN : 0 < eps := by dsimp [eps]; positivity
    have hH : eps ≤ 1 := by dsimp [eps]; linarith
    refine ⟨eps, hN, hH, ?_⟩
    intro j hG hj prep
    obtain ⟨D, hD, hDb⟩ := TransitionRamp.finite_majorant
      (ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 ·) N
    let naturalScale := AxisReference.stabilityScale prep.inputs.coefficients.epsilon
      (NaturalProfile.profileErrorConstant prep.inputs)
    let Λ0 := max (max (max 1 prep.scaleBound) naturalScale) (3 * D / delta)
    have hL1 : 1 ≤ Λ0 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hI : prep.scaleBound ≤ Λ0 :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨Λ0, hL1, hI, ?_⟩
    intro Λ hΛlarge hΛ0
    have hΛ : 0 < Λ := zero_lt_one.trans_le (hL1.trans hΛ0)
    have hU : naturalScale ≤ Λ := (le_max_right _ _).trans ((le_max_left _ _).trans hΛ0)
    have hLD : 3 * D / delta ≤ Λ := (le_max_right _ _).trans hΛ0
    obtain ⟨B, hB, K, hK, BJ0, hA9, hA8⟩ := TransitionRamp.ordered_seed_bounds
      prep.inputs hΛ hj prep.sigma_pos hU F.axisDatum_contDiff N
    let BJ := max BJ0 q.logarithm
    have hBJ : 1 ≤ BJ := hA9.trans (le_max_left _ _)
    have hqJ : q.logarithm ≤ BJ := le_max_right _ _
    obtain ⟨T, hT, hA0⟩ := ShapeTransition.exists_duration (2 * BJ) (by positivity)
    have hA4 : ∀ᶠ C in atTop, prefixBudget q B K BJ T C < rho / (4 * q.normalizer) :=
      ((fun {F : OutgoingProfile.Profile} {N : ℕ} (q : FixedBounds F N)
        (B K BJ T : ℝ) ↦ (((fun N (B K L BG KA T : ℝ) {P : ℝ} (hP : P ≠ 0) ↦ show Tendsto (vanishingSum N B K L BG KA T P) atTop (𝓝 0) by
          have h := tendsto_finsetSum (Finset.range (N + 1)) (fun n _ =>
            (ShapeTransition.vanishingDebtBound_tendsto n B K L BG KA T hP).abs)
          unfold vanishingSum
          simpa only [abs_zero, Finset.sum_const_zero] using h) _ _ _ _ _ _ _ F.data.core.P_pos.ne') : Tendsto (prefixBudget q B K BJ T) atTop (𝓝 0))) q B K BJ T).eventually
        (gt_mem_nhds (div_pos hrho (by have := q.normalizer_pos; positivity)))
    have hA := ShapeTransition.separation_eventually_before T F.data.core.P_pos (-8)
    obtain ⟨Cmin, hB2⟩ := eventually_atTop.1 (hA4.and hA)
    let C0 := max (max 1 (NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta)) Cmin
    have hA1 : 1 ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
    have hW : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C0 :=
      (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨T, hT, C0, hA1, hW, ?_⟩
    intro C hClarge hC0 E c hcT hc
    have hC1 : 1 ≤ C := hA1.trans hC0
    have hA6 : 0 < C := zero_lt_one.trans_le hC1
    have hR := hB2 C ((le_max_right _ _).trans hC0)
    have hF := hA8 C hA6 E.profile c.referenceWidth c.referenceWidth_pos c.referenceWidth_small
      c.activationTime c.kappa c.axialWidth c.angularWidth c.before_big c.axialWidth_pos
      c.angularWidth_pos (hc.mono hH)
    have hsj : SeedJets c N B K BJ := by
      refine ⟨?_, ?_, ?_⟩
      · intro X hX eta hη n hn
        exact (hF.1 X hX eta hη n hn).2
      · intro X hX eta hη n hn
        exact (hF.1 X hX eta hη n hn).1
      · intro eta hη n hn
        exact (hF.2 eta hη n hn).1.trans (le_max_left _ _)
    have hV : c.separation < exp (-8) := by
      simp only [NominalProfile.Controls.separation, hcT]
      exact hR.2
    have hcp : prefixBudget q B K BJ c.shapeTime C < rho / (4 * q.normalizer) := by
      simpa only [hcT] using hR.1
    have hJ : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
        |iteratedDeriv n (fun e => c.initialAxial e - 4 * e) eta| ≤ driftBudget q rho := by
      intro eta hη n hn
      have hh := actual_endpoint_drift c hc hη hn
      change _ ≤ ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ + eps + |j| at hh
      apply hh.trans
      change ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ + eps + |j| ≤ delta
      have hjb : |j| ≤ delta / 3 := hG
      dsimp [eps]
      linarith [(fun n (hn : n ≤ N) ↦ show ReferenceJetBounds.jetConstant prep.inputs.coefficients 0 n / Λ ≤ delta / 3 by
          apply (div_le_iff₀ hΛ).2
          have hm := (div_le_iff₀ hd).1 hLD
          linarith [hDb n hn]) n hn]
    refine ⟨hV, (fun {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
        (c : NominalProfile.Controls A) {N : ℕ} (q : FixedBounds F N) {B K BJ rho : ℝ}
        (hj : SeedJets c N B K BJ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hBJ : 1 ≤ BJ)
        (hqJ : q.logarithm ≤ BJ) (hrho : 0 < rho)
        (hC : 1 ≤ A.normalization) (hA : c.separation ≤ exp (-8))
        (hp : prefixBudget q B K BJ c.shapeTime A.normalization < rho / (4 * q.normalizer))
        (hJ : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
          |iteratedDeriv n (fun e => c.initialAxial e - 4 * e) eta| ≤ driftBudget q rho) ↦ show ∀ n ≤ N, ∀ eta ∈ Icc (-1 : ℝ) 1,
          ‖iteratedFDeriv ℝ n (NominalProfile.normalizedDebt F c.debt) eta‖ < rho by
        have hA4 : q.normalizer * prefixBudget q B K BJ c.shapeTime A.normalization < rho / 4 := by
          have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) q.normalizer_pos)).1 hp
          linarith
        have hB3 : q.normalizer * (driftBudget q rho * driftFactor N q.axial q.angular) ≤ rho / 4 := by
          have hd := driftFactor_pos N (zero_le_one.trans q.axial_one) (zero_le_one.trans q.angular_one)
          have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos q.normalizer_pos hd))).1
            (min_le_right 1 (rho / (4 * (q.normalizer * driftFactor N q.axial q.angular))))
          change driftBudget q rho * (4 * (q.normalizer * driftFactor N q.axial q.angular)) ≤ rho at hm
          linarith
        intro n hn eta hη
        exact (((fun {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
              (c : NominalProfile.Controls A) {N : ℕ} (q : FixedBounds F N) {B K BJ delta : ℝ}
              (hj : SeedJets c N B K BJ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hBJ : 1 ≤ BJ)
              (hqJ : q.logarithm ≤ BJ) (hd : 0 ≤ delta) (hd1 : delta ≤ 1)
              (hC : 1 ≤ A.normalization) (hA : c.separation ≤ exp (-8))
              (hJ : ∀ eta ∈ Icc (-1 : ℝ) 1, ∀ n ≤ N,
                |iteratedDeriv n (fun e => c.initialAxial e - 4 * e) eta| ≤ delta) ↦ show JetBounds.FiniteJetBound N (NominalProfile.normalizedDebt F c.debt) (Icc (-1 : ℝ) 1)
                (q.normalizer * (prefixBudget q B K BJ c.shapeTime A.normalization +
                  delta * driftFactor N q.axial q.angular)) by
              let D := prefixBudget q B K BJ c.shapeTime A.normalization + delta * driftFactor N q.axial q.angular
              intro n hn eta hη
              rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, (show NominalProfile.normalizedDebt F c.debt =ᶠ[𝓝 eta]
                  NominalProfile.normalizedDebt F (-extendedDebt c ·) by
                  filter_upwards [debt_eventuallyEq_negative_extended c hA hη] with e he
                  simp only [NominalProfile.normalizedDebt, he]).iteratedDeriv_eq n,
                ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              exact (q.normalize (-extendedDebt c ·) (extendedDebt_smooth c hA).neg D (add_nonneg (prefixBudget_nonneg q _ _ _ _ _)
                  (mul_nonneg hd (driftFactor_pos N (zero_le_one.trans q.axial_one) (zero_le_one.trans q.angular_one)).le) : 0 ≤ D) (show JetBounds.FiniteJetBound N (-extendedDebt c ·) (Icc (-1 : ℝ) 1) D by
                  intro n hn eta hη
                  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_neg, norm_neg,
                    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
                  apply (extendedDebt_bound c hj hB hK hBJ (zero_le_one.trans q.axial_one)
                    (zero_le_one.trans q.angular_one) hd hC hA
                    (fun e he k hk => (q.logarithm_jets e he k hk).trans hqJ)
                    q.axial_jets q.angular_jets hJ hn hη).trans
                  exact add_le_add ((fun {N n : ℕ} (hn : n ≤ N) (B K L BG KA T P C : ℝ) ↦ show ShapeTransition.vanishingDebtBound n B K L BG KA (ShapeTransition.separation T C P) C ≤
                      vanishingSum N B K L BG KA T P C by
                      apply (le_abs_self _).trans
                      exact Finset.single_le_sum
                        (f := fun n => |ShapeTransition.vanishingDebtBound n B K L BG KA (ShapeTransition.separation T C P) C|)
                        (fun _ _ => abs_nonneg _)
                        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) hn _ _ _ _ _ _ _ _)
                    ((fun {N n : ℕ} (hn : n ≤ N) {BG KA delta : ℝ}
                    (hBG : 0 ≤ BG) (hKA : 0 ≤ KA) (hd : 0 ≤ delta) (hd1 : delta ≤ 1) ↦ show ShapeTransition.restorationBound n BG KA delta ≤ delta * driftFactor N BG KA by
                        have hp : (2 : ℝ) ^ n ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hn
                        unfold ShapeTransition.restorationBound driftFactor
                        gcongr) hn (zero_le_one.trans q.axial_one) (zero_le_one.trans q.angular_one) hd hd1))) n hn eta hη) c q hj hB hK hBJ hqJ
            (driftBudget_pos q hrho).le (driftBudget_le_one q rho) hC hA hJ) n hn eta hη).trans_lt (by linarith)) c q hsj (zero_le_one.trans hB)
      (zero_le_one.trans hK) hBJ hqJ hrho hC1 hV.le hcp hJ, ?_⟩
    intro y eta hη
    have hli := hsj.logarithm eta hη 0 (Nat.zero_le _)
    have hB1 := (q.logarithm_jets eta hη 0 (Nat.zero_le _)).trans hqJ
    simp only [iteratedDeriv_zero] at hli hB1
    have hA7 : |ShapeTransition.logShape eta - c.initialShape eta| ≤ 2 * BJ :=
      (abs_sub _ _).trans (by linarith)
    simp only [hcT]
    exact hA0 c.initialShape C y eta hA7
  refine ⟨eps, hN, hH, ?_⟩
  intro j hG hj prep nu hnu hB0
  obtain ⟨L0, hL0, hI, hA3⟩ := hO j hG hj prep
  obtain ⟨M, hM, hQ⟩ := ActivationContinuation.exists_activation_continuation
    prep.inputs hj prep.sigma_pos F.axisDatum_contDiff hnu hB0
  refine ⟨max L0 M, hL0.trans (le_max_left _ _), ?_⟩
  intro Λ hΛ hΛ0
  have hLΛ : L0 ≤ Λ := (le_max_left _ _).trans hΛ0
  have hΛlarge : prep.scaleBound ≤ Λ := hI.trans hLΛ
  obtain ⟨T, hT, Cmatch, hY, hA2, hZ⟩ := hA3 Λ hΛlarge hLΛ
  obtain ⟨Ccontinue, hA5, hL⟩ :=
    hQ Λ hΛ ((le_max_right _ _).trans hΛ0)
  refine ⟨T, hT, max Cmatch Ccontinue, hY.trans (le_max_left _ _), ?_⟩
  intro C hC0
  have hCm : Cmatch ≤ C := (le_max_left _ _).trans hC0
  have hClarge : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C := hA2.trans hCm
  obtain ⟨E, hE⟩ := hL C ((le_max_right _ _).trans hC0)
  refine ⟨hΛlarge, hClarge, E, ?_⟩
  intro J epsilon hS
  obtain ⟨w⟩ := hE (max N J) (min eps epsilon) (lt_min hN hS)
  let A := NominalProfile.AxisStage.ofEntrance hj prep Λ C hΛlarge hClarge E
  let c := NominalProfile.Controls.ofContinuation A w T hT
  have hc : SmallControl c (max N J) (min eps epsilon) := w.logarithmic_control
  have hm : MatchingBounds c N rho :=
    hZ C hClarge hCm E c rfl ((hc.of_le (le_max_left _ _)).mono (min_le_left _ _))
  exact ⟨w, hm, fun _ hη => hm.smallDebt hradius hη⟩

end NavierStokes.MatchingDebtBounds

end
