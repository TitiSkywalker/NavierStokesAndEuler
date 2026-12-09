module

public import NavierStokes.ShapeTransition
public import NavierStokes.FiveProfileMoments
public import NavierStokes.OutgoingHistories
public import NavierStokes.ExtendedHeatedOutgoing
public import NavierStokes.ActivationContinuation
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
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Balancing
public import NavierStokes.HeatedOutgoing
public import NavierStokes.NaturalEntrance
public import NavierStokes.OutgoingDilation
public import NavierStokes.ReferencePath
public import NavierStokes.TransitionRamp
open Real

@[expose] public section

/-!
# A common witness for nominal-profile assembly

The outgoing schedule, angular reset, corrected amplitude, and pressure datum
are fixed first.  The natural-axis construction below uses exactly that datum
and that value of `h`.  The five-row correction is a fixed, constructed local
inverse applied to the actual debt of the assembled prefix.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open NavierStokes.OutgoingProfile

namespace NavierStokes.NominalProfile
open scoped Topology ContDiff BigOperators

abbrev Point := ℝ × ℝ
abbrev Field := Point → ℝ
abbrev Debt := FiveProfileMoments.Debt
abbrev Coeff := FiveProfileMoments.Coeff

/-- The axis choices are made after fixing this particular outgoing profile. -/
structure AxisPreparation (F : Profile) (j : ℝ) where
  delta : ℝ
  sigma : ℝ
  delta_pos : 0 < delta
  sigma_pos : 0 < sigma
  inputs : NaturalAxisCoefficients.AnalyticInputs F.data.h j sigma F.axisDatum
  scaleBound : ℝ
  scaleBound_pos : 0 < scaleBound
  entrances : ∀ Λ, scaleBound ≤ Λ → ∀ C,
    NaturalEntrance.entranceNormalization inputs Λ delta ≤ C →
      Nonempty (NaturalEntrance.EntranceProfile inputs Λ C)

/-- The scale is selected before the normalization; both retain the same
outgoing profile and the same analytic axis data. -/
structure AxisStage (F : Profile) where
  j : ℝ
  small : NaturalAxisData.SmallParameters F.data.h j
  preparation : AxisPreparation F j
  scale : ℝ
  normalization : ℝ
  scale_large : preparation.scaleBound ≤ scale
  normalization_large :
    NaturalEntrance.entranceNormalization preparation.inputs scale preparation.delta ≤ normalization
  chosenNatural : NaturalEntrance.EntranceProfile preparation.inputs scale normalization

namespace AxisStage
open scoped Topology ContDiff BigOperators

variable {F : Profile} (A : AxisStage F)

theorem scale_pos : 0 < A.scale := A.preparation.scaleBound_pos.trans_le A.scale_large

theorem normalization_pos : 0 < A.normalization :=
  (exp_pos _).trans_le ((NaturalEntrance.entranceNormalization_ge A.preparation.inputs
    A.scale_pos A.preparation.delta_pos).trans A.normalization_large)

noncomputable def natural : NaturalEntrance.EntranceProfile A.preparation.inputs A.scale A.normalization :=
  A.chosenNatural

noncomputable def referenceInput : ReferencePath.Input :=
  ReferencePath.Input.ofNatural A.scale_pos A.natural.profile.family

noncomputable def reference (δ : ℝ) (hδ : 0 < δ) (hδsmall : 2 * δ < ReferencePath.rampLimit) :
    ProfileHistories.Profiles A.referenceInput.radialDomain :=
  A.referenceInput.histories hδ hδsmall F.axisDatum F.axisDatum_contDiff

/-- The stocks used in ACT come from this exact REF profile. -/
noncomputable def activation (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : 2 * δ < ReferencePath.rampLimit) :
    TransitionRamp.StockReference ReferencePath.parameterInterval :=
  TransitionRamp.ofNatural A.natural.profile.family A.scale_pos A.small hδ hδsmall
    F.axisDatum_contDiff

theorem activation_initial δ hδ
    hδsmall T κ w₁ w₂ {p : Point}
    (hp : p.1 ≤ 4 / A.scale) :
    (A.activation δ hδ hδsmall).physicalF T κ w₁ w₂ p = A.natural.profile.family.f p ∧
      (A.activation δ hδ hδsmall).physicalU T κ w₁ p = A.natural.profile.family.U p := by
  constructor
  · rw [TransitionRamp.StockReference.physicalF_before _ _ _ _ _ hp]
    exact A.referenceInput.refF_eq_natural_initial δ hp
  · rw [TransitionRamp.StockReference.physicalU_before _ _ _ _ hp]
    exact A.referenceInput.refU_eq_natural_initial δ hp

end AxisStage

/-! ## Matching geometry: the radius is derived from the same normalization -/

noncomputable def Xi : ℝ := 110
noncomputable def matchingRadius (F : Profile) (C : ℝ) : ℝ :=
  ShapeTransition.resetRadius Xi C F.data.core.P
noncomputable def matchFraction : ℝ := exp (-5)
theorem Xi_pos : 0 < Xi := by norm_num [Xi]
theorem matchingRadius_pos F {C} (hC : 0 < C) : 0 < matchingRadius F C :=
  mul_pos Xi_pos (pow_pos (mul_pos hC F.data.core.P_pos) 10)
theorem matchFraction_pos : 0 < matchFraction := exp_pos _
theorem matchFraction_lt_one : matchFraction < 1 := exp_lt_one_iff.2 (by norm_num)

/-- Any fixed outgoing radius bound and shape-separation test can be met by
the later choice of `C`; no outgoing parameter is reselected. -/
theorem eventually_matching_geometry F T radiusFloor normFloor :
    ∀ᶠ C in atTop, 0 < C ∧ normFloor ≤ C ∧ radiusFloor < matchingRadius F C ∧
      ShapeTransition.separation T C F.data.core.P < exp (-8) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop normFloor,
    ((show Tendsto (matchingRadius F) atTop atTop by
        have hcp : Tendsto (fun C => C * F.data.core.P) atTop atTop :=
          (tendsto_mul_const_atTop_of_pos F.data.core.P_pos).2 tendsto_id
        exact (tendsto_const_mul_atTop_of_pos Xi_pos).2 ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hcp))).eventually (eventually_gt_atTop radiusFloor),
    ShapeTransition.separation_eventually_before T F.data.core.P_pos (-8)] with C hC hn hr hs
  exact ⟨hC, hn, hr, hs⟩

noncomputable def resetPatch : FiveProfileMoments.Patch where
  left := exp (-6)
  right := exp (-5)
  left_pos := exp_pos _
  ordered := exp_lt_exp.2 (by norm_num)

noncomputable def idealAmplitude (F : Profile) (eta : ℝ) : ℝ :=
  F.data.core.P * OutgoingSchedule.shape eta
noncomputable def idealU (eta : ℝ) : ℝ := 4 * eta
noncomputable def idealE (F : Profile) (p : Point) : ℝ :=
  idealAmplitude F p.2 * p.1 ^ (1 / 10 : ℝ)

theorem idealAmplitude_pos F eta : 0 < idealAmplitude F eta :=
  mul_pos F.data.core.P_pos (OutgoingSchedule.shape_pos eta)
theorem idealAmplitude_smooth F : ContDiff ℝ ∞ (idealAmplitude F) :=
  contDiff_const.mul OutgoingSchedule.shape_contDiff
theorem idealU_smooth : ContDiff ℝ ∞ idealU := contDiff_const.mul contDiff_id

/-- One normalized inverse is fixed before the prefix debt is supplied. -/
structure ResetSolver where
  solve : Coeff → Coeff
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  bound_pos : 0 < bound
  smooth : ContDiffOn ℝ ∞ solve (Metric.ball 0 radius)
  at_zero : solve 0 = 0
  equation : ∀ q ∈ Metric.ball (0 : Coeff) radius,
    FiveProfileMoments.normalizedMap resetPatch (1 / 10) (solve q) = q
  positive : ∀ q ∈ Metric.ball (0 : Coeff) radius, ∀ x, 0 < x →
    0 < x ^ (1 / 10 : ℝ) + FiveProfileMoments.e resetPatch (solve q) x
  norm_bound : ∀ q ∈ Metric.ball (0 : Coeff) radius, ‖solve q‖ ≤ bound * ‖q‖

theorem resetSolver_exists : Nonempty ResetSolver := by
  obtain ⟨g, r, C, hr, hC, hg, hg0, he⟩ :=
    FiveProfileMoments.exists_normalized_repair resetPatch (1 / 10) FiveProfileMoments.good_initial
  exact ⟨⟨g, r, C, hr, hC, hg, hg0, fun q hq => (he q hq).1,
    fun q hq => (he q hq).2.2.2, fun q hq => (he q hq).2.1⟩⟩

noncomputable def resetSolver : ResetSolver := Classical.choice resetSolver_exists

noncomputable def normalizedDebt (F : Profile) (debt : ℝ → Debt) (eta : ℝ) : Coeff :=
  FiveProfileMoments.normalizedDebt (idealAmplitude F eta) (idealU eta) (debt eta)

noncomputable def resetCoefficients (F : Profile) (debt : ℝ → Debt) (eta : ℝ) : Coeff :=
  resetSolver.solve (normalizedDebt F debt eta)

def SmallDebt (F : Profile) (debt : ℝ → Debt) (eta : ℝ) : Prop :=
  ‖normalizedDebt F debt eta‖ < resetSolver.radius

/-! ## Literal row densities and compact edits -/

noncomputable def density (U E : ℝ → ℝ) (x : ℝ) : Debt :=
  ![U x, sqrt (2 * x) * E x, U x * sqrt (2 * x) * E x,
    U x ^ 2 - E x ^ 2 / 2, E x ^ 2 / (2 * x)]

noncomputable def moments (U E : Field) (r eta : ℝ) : Debt :=
  fun i => ∫ x in Ioc 0 r, density (fun x => U (x, eta)) (fun x => E (x, eta)) x i

noncomputable def correctedU (F : Profile) (U : Field) (debt : ℝ → Debt) (p : Point) : ℝ :=
  U p + idealAmplitude F p.2 * FiveProfileMoments.u resetPatch (resetCoefficients F debt p.2) p.1
noncomputable def correctedE (F : Profile) (E : Field) (debt : ℝ → Debt) (p : Point) : ℝ :=
  E p + idealAmplitude F p.2 * FiveProfileMoments.e resetPatch (resetCoefficients F debt p.2) p.1

theorem corrected_unchanged F U E debt p
    (hp : p.1 ∉ Ioo resetPatch.left resetPatch.right) :
    correctedU F U debt p = U p ∧ correctedE F E debt p = E p := by
  simp [correctedU, correctedE, FiveProfileMoments.u_zero_outside resetPatch _ hp,
    FiveProfileMoments.e_zero_outside resetPatch _ hp]

attribute [local simp] density

theorem corrected_density F U E debt eta x
    (hU : ∀ x ∈ Ioo resetPatch.left resetPatch.right, U (x, eta) = idealU eta)
    (hE : ∀ x ∈ Ioo resetPatch.left resetPatch.right, E (x, eta) = idealE F (x, eta)) i :
    density (fun t => correctedU F U debt (t, eta)) (fun t => correctedE F E debt (t, eta)) x i =
      density (fun t => U (t, eta)) (fun t => E (t, eta)) x i +
        FiveProfileMoments.physicalDensity resetPatch (1 / 10)
          (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) x i := by
  unfold correctedU correctedE
  rw [(fun (U E dU dE : ℝ → ℝ) x i ↦ show density (fun t => U t + dU t) (fun t => E t + dE t) x i =
        density U E x i + FiveProfileMoments.profileChangeDensity U E dU dE x i by fin_cases i <;> simp [FiveProfileMoments.profileChangeDensity] <;> ring), FiveProfileMoments.local_profile_change resetPatch (1 / 10)
    (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) _ _ hU hE]

/-! ## Shape restoration in the same physical radius -/

noncomputable def restoredU (XR : ℝ) (old : Field) (p : Point) : ℝ :=
  let s := ShapeTransition.radialSwitch (XR * exp (-8)) 1 p.1
  (1 - s) * old p + s * idealU p.2

theorem restoredU_before {XR X} (hXR : 0 < XR)
    (hX : X ≤ XR * exp (-8)) old eta :
    restoredU XR old (X, eta) = old (X, eta) := by grind [restoredU, ShapeTransition.radialSwitch_zero, mul_pos, exp_pos]

theorem restoredU_scaled {XR x} (hXR : 0 < XR) (hx : 0 < x)
    old eta :
    restoredU XR old (XR * x, eta) =
      (1 - OutgoingSchedule.sigma (log x + 8)) * old (XR * x, eta) +
        OutgoingSchedule.sigma (log x + 8) * idealU eta := by
  have hA : XR * x / (XR * exp (-8)) = x / exp (-8) := by
    field_simp
  simp [restoredU, ShapeTransition.radialSwitch_eq
    (mul_pos hXR (exp_pos _)) (by norm_num : (0 : ℝ) < 1) (mul_pos hXR hx),
    hA, div_one, log_div hx.ne' (exp_pos _).ne', log_exp, sub_neg_eq_add]

theorem restoredU_after {XR x} (hXR : 0 < XR) (hx : exp (-7) ≤ x)
    old eta : restoredU XR old (XR * x, eta) = idealU eta := by
  have hx0 := (exp_pos (-7)).trans_le hx
  have hA : -7 ≤ log x := (le_log_iff_exp_le hx0).2 hx
  rw [restoredU_scaled hXR hx0 old eta,
    OutgoingSchedule.sigma_one (by linarith : 1 ≤ Real.log x + 8)]
  ring

noncomputable def preparedE (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf : Field)
    (p : Point) : ℝ :=
  sqrt (2 * (matchingRadius F C * p.1)) *
    ShapeTransition.shapeField Xi T li oldf (matchingRadius F C * p.1, p.2)

noncomputable def preparedU (F : Profile) (C : ℝ) (oldU : Field) (p : Point) : ℝ :=
  restoredU (matchingRadius F C) oldU (matchingRadius F C * p.1, p.2)

theorem matching_clock F {C x} (hC : 0 < C) (hx : 0 < x) :
    ShapeTransition.resetClock C F.data.core.P
      (log (matchingRadius F C * x / Xi)) = log x := by
  have hcp := mul_pos hC F.data.core.P_pos
  have hA : matchingRadius F C * x / Xi = (C * F.data.core.P) ^ 10 * x := by
    unfold matchingRadius ShapeTransition.resetRadius Xi
    ring
  rw [hA, log_mul (pow_pos hcp 10).ne' hx.ne', log_pow]
  unfold ShapeTransition.resetClock
  push_cast
  ring

theorem separation_clock F {C T x} (hC : 0 < C)
    (hx : ShapeTransition.separation T C F.data.core.P ≤ x) :
    T ≤ log (matchingRadius F C * x / Xi) := by
  have hp := pow_pos (mul_pos hC F.data.core.P_pos) 10
  have hx0 := (ShapeTransition.separation_pos T hC F.data.core.P_pos).trans_le hx
  have hA : matchingRadius F C * x / Xi = (C * F.data.core.P) ^ 10 * x := by
    unfold matchingRadius ShapeTransition.resetRadius Xi
    ring
  rw [hA]
  apply (le_log_iff_exp_le (mul_pos hp hx0)).2
  exact (div_le_iff₀ hp).1 hx |>.trans_eq (mul_comm _ _)

theorem preparedE_ideal F {C T x} (hC : 0 < C) (hT : 0 < T)
    (hx : ShapeTransition.separation T C F.data.core.P ≤ x)
    li oldf eta
    (hold : oldf (matchingRadius F C * x, eta) =
      C⁻¹ * exp (log (matchingRadius F C * x / Xi) / 10 + li eta) /
        sqrt (2 * (matchingRadius F C * x))) :
    preparedE F C T li oldf (x, eta) = idealE F (x, eta) := by
  have hx0 := (ShapeTransition.separation_pos T hC F.data.core.P_pos).trans_le hx
  have hX := mul_pos (matchingRadius_pos F hC) hx0
  unfold preparedE
  rw [ShapeTransition.shapeField_eq_profile Xi_pos hC hT hX li oldf eta hold,
    mul_div_cancel₀ _ (sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hX)).ne',
    ShapeTransition.angular_after_reset_clock hC F.data.core.P_pos hT
      (separation_clock F hC hx) li eta, matching_clock F hC hx0]
  simp only [ShapeTransition.idealAngular, idealE, idealAmplitude,
    rpow_def_of_pos hx0]
  congr 1
  congr 1
  ring

theorem preparedU_ideal F {C x} (hC : 0 < C)
    (hx : exp (-7) ≤ x) oldU eta :
    preparedU F C oldU (x, eta) = idealU eta :=
  restoredU_after (matchingRadius_pos F hC) hx oldU eta

/-! ## Splicing and the actual five-row debt -/

noncomputable def splice (r : ℝ) (inner outer : Field) (p : Point) : ℝ :=
  if p.1 ≤ r then inner p else outer p

theorem splice_inner {r} inner outer {p} (hp : p.1 ≤ r) :
    splice r inner outer p = inner p := ite_eq_left hp

theorem splice_outer {r} inner outer {p} (hp : r < p.1) :
    splice r inner outer p = outer p := ite_eq_right (not_le.2 hp)

noncomputable def baseU (F : Profile) (C : ℝ) (oldU : Field) : Field :=
  splice matchFraction (preparedU F C oldU) F.U
noncomputable def baseE (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf : Field) : Field :=
  splice matchFraction (preparedE F C T li oldf) F.E

/-- This is the literal discrepancy of the five histories at the join. -/
noncomputable def actualDebt (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field)
    (eta : ℝ) : Debt :=
  moments F.U F.E matchFraction eta -
    moments (baseU F C oldU) (baseE F C T li oldf) matchFraction eta

noncomputable def joinedU (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field) : Field :=
  correctedU F (baseU F C oldU) (actualDebt F C T li oldf oldU)
noncomputable def joinedE (F : Profile) (C T : ℝ) (li : ℝ → ℝ) (oldf oldU : Field) : Field :=
  correctedE F (baseE F C T li oldf) (actualDebt F C T li oldf oldU)

theorem baseU_ideal F {C x} (hC : 0 < C)
    (hx : x ∈ Ioo resetPatch.left resetPatch.right) oldU eta :
    baseU F C oldU (x, eta) = idealU eta := by
  rw [baseU, splice_inner _ _ hx.2.le]
  apply preparedU_ideal F hC _ oldU eta
  exact (exp_le_exp.2 (by norm_num : (-7 : ℝ) ≤ -6)).trans hx.1.le

theorem baseE_ideal F {C T} (hC : 0 < C) (hT : 0 < T)
    (hsep : ShapeTransition.separation T C F.data.core.P ≤ exp (-8))
    li oldf eta
    (hold : ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      oldf (matchingRadius F C * x, eta) =
        C⁻¹ * exp (log (matchingRadius F C * x / Xi) / 10 + li eta) /
          sqrt (2 * (matchingRadius F C * x))) :
    ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      baseE F C T li oldf (x, eta) = idealE F (x, eta) := by
  intro x hx
  rw [baseE, splice_inner _ _ hx.2.le]
  exact preparedE_ideal F hC hT (hsep.trans
    ((exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -6)).trans hx.1.le)) li oldf eta (hold x hx)

theorem joined_moments_at_match F {C T} (hC : 0 < C) (hT : 0 < T)
    (hsep : ShapeTransition.separation T C F.data.core.P ≤ exp (-8))
    li oldf oldU eta
    (hs : SmallDebt F (actualDebt F C T li oldf oldU) eta)
    (hold : ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      oldf (matchingRadius F C * x, eta) =
        C⁻¹ * exp (log (matchingRadius F C * x / Xi) / 10 + li eta) /
          sqrt (2 * (matchingRadius F C * x)))
    (hint : ∀ i, IntegrableOn (fun x => density
      (fun t => baseU F C oldU (t, eta)) (fun t => baseE F C T li oldf (t, eta)) x i)
        (Ioc 0 matchFraction)) :
    moments (joinedU F C T li oldf oldU) (joinedE F C T li oldf oldU) matchFraction eta =
      moments F.U F.E matchFraction eta := by
  rw [joinedU, joinedE, (fun F (U E : Field) debt (eta r : ℝ)
      (hr : resetPatch.right ≤ r) (hs : SmallDebt F debt eta)
      (hU : ∀ x ∈ Ioo resetPatch.left resetPatch.right, U (x, eta) = idealU eta)
      (hE : ∀ x ∈ Ioo resetPatch.left resetPatch.right, E (x, eta) = idealE F (x, eta))
      (hint : ∀ i : Fin 5, IntegrableOn
        (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x i) (Ioc 0 r)) ↦ show moments (correctedU F U debt) (correctedE F E debt) r eta = moments U E r eta + debt eta by
      ext i
      unfold moments
      simp_rw [corrected_density F U E debt eta _ hU hE i]
      rw [integral_add (hint i)
        ((FiveProfileMoments.physicalDensity_integrable resetPatch (1 / 10)
          (idealAmplitude F eta) (idealU eta) (idealAmplitude_pos F eta).ne'
          (resetCoefficients F debt eta) i).integrableOn),
        (fun F debt (eta r : ℝ)
          (hr : resetPatch.right ≤ r) i ↦ show (∫ x in Ioc 0 r, FiveProfileMoments.physicalDensity resetPatch (1 / 10)
            (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) x i) =
            FiveProfileMoments.physicalMoments resetPatch (1 / 10)
              (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) i by
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro x hx
            have hA : x ∉ Ioo resetPatch.left resetPatch.right := by
              intro hp
              exact hx ⟨resetPatch.left_pos.trans hp.1, hp.2.le.trans hr⟩
            rw [FiveProfileMoments.physicalDensity_zero_outside resetPatch (1 / 10)
              (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) hA]
            rfl) F debt eta r hr]
      exact congrArg (fun z => _ + z i) ((show FiveProfileMoments.physicalMoments resetPatch (1 / 10)
       (idealAmplitude F eta) (idealU eta) (resetCoefficients F debt eta) = debt eta by
          rw [FiveProfileMoments.physicalMoments_eq resetPatch (1 / 10) _ _ (idealAmplitude_pos F eta).ne', resetCoefficients, resetSolver.equation _ (mem_ball_zero_iff.2 hs)]
          exact FiveProfileMoments.physical_normalized_debt _ _ (idealAmplitude_pos F eta).ne' _))) F _ _ _ eta matchFraction le_rfl hs
    (fun x hx => baseU_ideal F hC hx oldU eta) (baseE_ideal F hC hT hsep li oldf eta hold) hint]
  unfold actualDebt
  abel

theorem joined_after_match F C T li oldf oldU
    {p} (hp : matchFraction < p.1) :
    joinedU F C T li oldf oldU p = F.U p ∧ joinedE F C T li oldf oldU p = F.E p := by
  rcases corrected_unchanged F (baseU F C oldU) (baseE F C T li oldf)
    (actualDebt F C T li oldf oldU) p (fun h => (not_le.2 hp) h.2.le : p.1 ∉ Ioo resetPatch.left resetPatch.right) with ⟨hU, hE⟩
  exact ⟨hU.trans (splice_outer _ _ hp), hE.trans (splice_outer _ _ hp)⟩

theorem moments_propagate {U E V G} {a r eta} (har : a ≤ r)
    (hU : ∀ i, IntegrableOn
      (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x i) (Ioc 0 r))
    (hV : ∀ i, IntegrableOn
      (fun x => density (fun t => V (t, eta)) (fun t => G (t, eta)) x i) (Ioc 0 r))
    (head : moments U E a eta = moments V G a eta)
    (tail : ∀ x, a < x → U (x, eta) = V (x, eta) ∧ E (x, eta) = G (x, eta)) :
    moments U E r eta = moments V G r eta := by
  ext i
  apply (fun {f g : ℝ → ℝ} {a r : ℝ} (har : a ≤ r)
      (hf : IntegrableOn f (Ioc 0 r)) (hg : IntegrableOn g (Ioc 0 r))
      (head : (∫ x in Ioc 0 a, f x) = ∫ x in Ioc 0 a, g x)
      (tail : ∀ x, a < x → f x = g x) ↦ show (∫ x in Ioc 0 r, f x) = ∫ x in Ioc 0 r, g x by
      have hA : Ioc (0 : ℝ) a ⊆ Ioc 0 r := Ioc_subset_Ioc_right har
      have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (f := fun x => f x - g x) (μ := volume) measurableSet_Ioc hA (by
          intro x hx
          have hax : a < x := lt_of_not_ge (hx.2 ⟨hx.1.1, ·⟩)
          change f x - g x = 0
          rw [tail x hax, sub_self])
      rw [integral_sub hf hg, integral_sub (hf.mono_set hA) (hg.mono_set hA), head,
        sub_self, sub_eq_zero] at he
      exact he) har (hU i) (hV i) (congrArg (fun z => z i) head)
  intro x hx
  rcases tail x hx with ⟨hUx, hEx⟩
  simp [density, hUx, hEx]

theorem corrected_density_integrable F U E debt
    eta r
    (hU : ∀ x ∈ Ioo resetPatch.left resetPatch.right, U (x, eta) = idealU eta)
    (hE : ∀ x ∈ Ioo resetPatch.left resetPatch.right, E (x, eta) = idealE F (x, eta))
    (hint : ∀ i, IntegrableOn
      (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x i) (Ioc 0 r))
    i : IntegrableOn (fun x => density
      (fun t => correctedU F U debt (t, eta)) (fun t => correctedE F E debt (t, eta)) x i)
        (Ioc 0 r) := by
  apply IntegrableOn.congr_fun ((hint i).add ((FiveProfileMoments.physicalDensity_integrable resetPatch (1 / 10)
    (idealAmplitude F eta) (idealU eta) (idealAmplitude_pos F eta).ne'
    (resetCoefficients F debt eta) i).integrableOn)) _ measurableSet_Ioc
  intro x _
  exact (corrected_density F U E debt eta x hU hE i).symm

theorem joined_moments F {C T r} (hC : 0 < C) (hT : 0 < T)
    (hr : matchFraction ≤ r)
    (hsep : ShapeTransition.separation T C F.data.core.P ≤ exp (-8))
    li oldf oldU eta
    (hs : SmallDebt F (actualDebt F C T li oldf oldU) eta)
    (hold : ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      oldf (matchingRadius F C * x, eta) =
        C⁻¹ * exp (log (matchingRadius F C * x / Xi) / 10 + li eta) /
          sqrt (2 * (matchingRadius F C * x)))
    (hint : ∀ i, IntegrableOn (fun x => density
      (fun t => baseU F C oldU (t, eta)) (fun t => baseE F C T li oldf (t, eta)) x i) (Ioc 0 r))
    (hout : ∀ i, IntegrableOn (fun x => density
      (fun t => F.U (t, eta)) (fun t => F.E (t, eta)) x i) (Ioc 0 r)) :
    moments (joinedU F C T li oldf oldU) (joinedE F C T li oldf oldU) r eta =
      moments F.U F.E r eta := by
  apply moments_propagate hr
    (corrected_density_integrable F _ _ _ eta r (fun x hx => baseU_ideal F hC hx oldU eta)
      (baseE_ideal F hC hT hsep li oldf eta hold) hint) hout
  · exact joined_moments_at_match F hC hT hsep li oldf oldU eta hs hold
      (fun i => (hint i).mono_set (Ioc_subset_Ioc_right hr))
  · exact fun x hx => joined_after_match F C T li oldf oldU hx

theorem joined_before_patch F C T li oldf oldU
    {p} (hp : p.1 ≤ resetPatch.left) :
    joinedU F C T li oldf oldU p = preparedU F C oldU p ∧
      joinedE F C T li oldf oldU p = preparedE F C T li oldf p := by
  have hm : p.1 ≤ matchFraction := hp.trans resetPatch.ordered.le
  rcases corrected_unchanged F (baseU F C oldU) (baseE F C T li oldf)
    (actualDebt F C T li oldf oldU) p (fun h => (not_lt.2 hp) h.1 : p.1 ∉ Ioo resetPatch.left resetPatch.right) with ⟨hU, hE⟩
  exact ⟨hU.trans (splice_inner _ _ hm), hE.trans (splice_inner _ _ hm)⟩

/-! ## A concrete continuation of this axis witness -/

/-- These are only scalar clock choices.  No cone inequality or moment
compatibility is included in the data. -/
structure Controls {F : Profile} (A : AxisStage F) where
  referenceWidth : ℝ
  referenceWidth_pos : 0 < referenceWidth
  referenceWidth_small : 2 * referenceWidth < ReferencePath.rampLimit
  activationTime : ℝ
  activationTime_pos : 0 < activationTime
  activationTime_le : activationTime ≤ referenceWidth
  kappa : ℝ
  kappa_pos : 0 < kappa
  kappa_le_one : kappa ≤ 1
  axialWidth : ℝ
  axialWidth_pos : 0 < axialWidth
  angularWidth : ℝ
  angularWidth_pos : 0 < angularWidth
  before_big : referenceWidth ≤
    (A.activation referenceWidth referenceWidth_pos referenceWidth_small).bigTime
  finish : (A.activation referenceWidth referenceWidth_pos referenceWidth_small).bigTime +
    axialWidth + angularWidth ≤
      (A.activation referenceWidth referenceWidth_pos referenceWidth_small).finalTime
  shapeTime : ℝ
  shapeTime_pos : 0 < shapeTime

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

noncomputable def reference : TransitionRamp.StockReference ReferencePath.parameterInterval :=
  A.activation c.referenceWidth c.referenceWidth_pos c.referenceWidth_small

noncomputable def seedF : Field :=
  c.reference.physicalF c.activationTime c.kappa c.axialWidth c.angularWidth
noncomputable def seedU : Field :=
  c.reference.physicalU c.activationTime c.kappa c.axialWidth
noncomputable def initialShape : ℝ → ℝ :=
  c.reference.endpointLog c.activationTime c.kappa c.axialWidth c.angularWidth A.normalization
noncomputable def initialAxial : ℝ → ℝ :=
  c.reference.endpointU c.activationTime c.kappa c.axialWidth

theorem reference_radius : c.reference.radius0 = 4 / A.scale := rfl
theorem reference_before_big : 0 < c.reference.bigTime :=
  c.referenceWidth_pos.trans_le c.before_big
theorem radius_before_Xi : c.reference.radius0 < 110 :=
  (c.reference.radius0_lt_100 c.reference_before_big).trans (by norm_num)

theorem seedF_smooth : ContDiffOn ℝ ∞ c.seedF A.referenceInput.radialDomain.carrier :=
  TransitionRamp.physicalF_smooth A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos

theorem seedU_smooth : ContDiffOn ℝ ∞ c.seedU A.referenceInput.radialDomain.carrier :=
  TransitionRamp.physicalU_smooth A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos

theorem seedF_positive {p} (hη : p.2 ∈ ReferencePath.parameterInterval) (hX : 0 ≤ p.1) :
    0 < c.seedF p := by
  apply TransitionRamp.physicalF_positive A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime c.kappa c.axialWidth c.angularWidth _ hX
  exact ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le hX), hη⟩

theorem seed_initial {p} (hp : p.1 ≤ 4 / A.scale) :
    c.seedF p = A.natural.profile.family.f p ∧ c.seedU p = A.natural.profile.family.U p :=
  A.activation_initial c.referenceWidth c.referenceWidth_pos c.referenceWidth_small
    c.activationTime c.kappa c.axialWidth c.angularWidth hp

theorem seed_activation {p} (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hp : p.1 ≤ (4 / A.scale) * exp c.referenceWidth) :
    c.seedF p = StressActivation.FromReference.f A.referenceInput
      c.activationTime c.kappa c.referenceWidth p ∧
    c.seedU p = StressActivation.FromReference.U A.referenceInput
      c.activationTime c.kappa c.referenceWidth p :=
  TransitionRamp.physical_fields_eq_activation A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos hη hp

theorem initialShape_smooth : ContDiffOn ℝ ∞ c.initialShape ReferencePath.parameterInterval :=
  c.reference.endpointLog_smooth ReferencePath.parameterInterval_open _ _ _ _ _

theorem initialAxial_smooth : ContDiffOn ℝ ∞ c.initialAxial ReferencePath.parameterInterval :=
  c.reference.endpointU_smooth ReferencePath.parameterInterval_open _ _ _

theorem seedF_held {X eta} (hX : Xi ≤ X) (hη : eta ∈ ReferencePath.parameterInterval) :
    c.seedF (X, eta) = A.normalization⁻¹ *
      exp (log (X / Xi) / 10 + c.initialShape eta) / sqrt (2 * X) :=
  c.reference.physicalF_held ReferencePath.parameterInterval_open c.angularWidth_pos c.finish
    c.radius_before_Xi A.normalization_pos hX hη

theorem seedU_held {X eta} (hX : Xi ≤ X) (hη : eta ∈ ReferencePath.parameterInterval) :
    c.seedU (X, eta) = c.initialAxial eta :=
  c.reference.physicalU_held ReferencePath.parameterInterval_open c.axialWidth_pos
    (by
      have hf : c.reference.bigTime + c.axialWidth + c.angularWidth ≤ c.reference.finalTime := c.finish
      linarith [c.angularWidth_pos]) c.radius_before_Xi hX hη

/-- The nominal fields are functions of the actual stock-controlled seed. -/
noncomputable def debt : ℝ → Debt :=
  actualDebt F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
noncomputable def normalizedE : Field :=
  joinedE F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
noncomputable def normalizedU : Field :=
  joinedU F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
noncomputable def radius (_c : Controls A) : ℝ := matchingRadius F A.normalization
noncomputable def E (p : Point) : ℝ := c.normalizedE (p.1 / c.radius, p.2)
noncomputable def U (p : Point) : ℝ := c.normalizedU (p.1 / c.radius, p.2)
noncomputable def H (p : Point) : ℝ := sqrt (2 * p.1) * c.E p
theorem radius_pos : 0 < c.radius := matchingRadius_pos F A.normalization_pos

theorem normalized_after_match {p} (hp : matchFraction < p.1) :
    c.normalizedU p = F.U p ∧ c.normalizedE p = F.E p :=
  joined_after_match F A.normalization c.shapeTime c.initialShape c.seedF c.seedU hp

theorem physical_after_match {p} (hp : c.radius * matchFraction < p.1) :
    c.U p = OutgoingDilation.U F c.radius p ∧ c.E p = OutgoingDilation.E F c.radius p := c.normalized_after_match ((lt_div_iff₀ c.radius_pos).2 (by simpa [mul_comm] using hp))

theorem shape_clock_after_Xi {x}
    (hx : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ x) :
    Xi ≤ c.radius * x := by
  calc
    Xi ≤ Xi * exp c.shapeTime := le_mul_of_one_le_right Xi_pos.le (one_le_exp_iff.2 c.shapeTime_pos.le : 1 ≤ exp c.shapeTime)
    _ = c.radius * ShapeTransition.separation c.shapeTime A.normalization F.data.core.P := (ShapeTransition.resetRadius_mul_separation Xi c.shapeTime A.normalization F.data.core.P
        (mul_pos A.normalization_pos F.data.core.P_pos).ne' : c.radius * ShapeTransition.separation c.shapeTime A.normalization F.data.core.P =
      Xi * exp c.shapeTime).symm
    _ ≤ c.radius * x := mul_le_mul_of_nonneg_left hx c.radius_pos.le

theorem held_on_patch
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {eta} (hη : eta ∈ ReferencePath.parameterInterval) :
    ∀ x ∈ Ioo resetPatch.left resetPatch.right,
      c.seedF (c.radius * x, eta) = A.normalization⁻¹ *
        exp (log (c.radius * x / Xi) / 10 + c.initialShape eta) /
          sqrt (2 * (c.radius * x)) := by
  intro x hx
  apply c.seedF_held _ hη
  exact c.shape_clock_after_Xi (hsep.trans
    ((exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -6)).trans hx.1.le))

theorem physical_before_Xi
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p} (hp : p.1 ≤ Xi) :
    c.U p = c.seedU p ∧ c.E p = sqrt (2 * p.1) * c.seedF p := by
  have hi : Xi ≤ c.radius * exp (-8) := c.shape_clock_after_Xi hsep
  have he := joined_before_patch F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
    (p := (p.1 / c.radius, p.2)) (((div_le_iff₀ c.radius_pos).2 (by simpa [mul_comm] using hp.trans hi) : p.1 / c.radius ≤ exp (-8)).trans (exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -6)) : p.1 / c.radius ≤ resetPatch.left)
  change c.U p = c.seedU p ∧ c.E p = sqrt (2 * p.1) * c.seedF p
  constructor
  · change joinedU F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
      (p.1 / c.radius, p.2) = _
    rw [he.1]
    change restoredU c.radius c.seedU (c.radius * (p.1 / c.radius), p.2) = _
    rw [mul_div_cancel₀ _ c.radius_pos.ne', restoredU_before c.radius_pos (hp.trans hi)]
  · change joinedE F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
      (p.1 / c.radius, p.2) = _
    rw [he.2]
    change sqrt (2 * (c.radius * (p.1 / c.radius))) *
      ShapeTransition.shapeField Xi c.shapeTime c.initialShape c.seedF
        (c.radius * (p.1 / c.radius), p.2) = _
    rw [mul_div_cancel₀ _ c.radius_pos.ne',
      ShapeTransition.shapeField_before Xi_pos c.shapeTime_pos hp]

noncomputable def f (p : Point) : ℝ :=
  if p.1 ≤ Xi then c.seedF p else c.E p / sqrt (2 * p.1)

theorem f_before_Xi {p} (hp : p.1 ≤ Xi) : c.f p = c.seedF p := ite_eq_left hp

theorem E_eq_sqrt_mul_f
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p} (hX : 0 < p.1) : c.E p = sqrt (2 * p.1) * c.f p := by
  by_cases hp : p.1 ≤ Xi
  · rw [c.f_before_Xi hp]
    exact (c.physical_before_Xi hsep hp).2
  · rw [f, ite_eq_right hp, mul_div_cancel₀ _
      (sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hX)).ne']

end Controls

/-! ## Regular parameter-dependent prefix integrals -/

noncomputable def scaledDomain (D : ProfileHistories.RadialDomain) (R : ℝ) :
    ProfileHistories.RadialDomain where
  carrier := {p | (R * p.1, p.2) ∈ D.carrier}
  isOpen := D.isOpen.preimage ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  scale_mem := by
    intro p hp t ht
    have hs := D.scale_mem (R * p.1, p.2) hp t ht
    change (R * (t * p.1), p.2) ∈ D.carrier
    simpa [mul_left_comm R t] using hs

noncomputable def regularDensity {D : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (p : Point) : Debt :=
  ![P.U p, P.H p, P.transportDensity p, P.energyDensity p, P.f p ^ 2]

theorem regularDensity_smooth {D}
    (P : ProfileHistories.Profiles D) i :
    ContDiffOn ℝ ∞ (regularDensity P · i) D.carrier := by
  fin_cases i
  · exact P.U_smooth
  · exact P.H_smooth
  · exact P.transportDensity_smooth
  · exact P.energyDensity_smooth
  · exact P.f_smooth.pow 2

theorem regularDensity_eq {D}
    (P : ProfileHistories.Profiles D) {x} (hx : 0 < x) eta :
    density (fun t => P.U (t, eta)) (fun t => P.E (t, eta)) x = regularDensity P (x, eta) := by
  ext i
  fin_cases i
  · rfl
  · change sqrt (2 * x) * (sqrt (2 * x) * P.f (x, eta)) = 2 * x * P.f (x, eta)
    rw [← mul_assoc, mul_self_sqrt (show 0 ≤ 2 * x by positivity)]
  · change P.U (x, eta) * sqrt (2 * x) * (sqrt (2 * x) * P.f (x, eta)) =
      P.U (x, eta) * (2 * x * P.f (x, eta))
    calc
      _ = (sqrt (2 * x) * sqrt (2 * x)) * (P.U (x, eta) * P.f (x, eta)) := by ring
      _ = _ := by rw [mul_self_sqrt (show 0 ≤ 2 * x by positivity)]; ring
  · change P.U (x, eta) ^ 2 - (sqrt (2 * x) * P.f (x, eta)) ^ 2 / 2 =
      P.U (x, eta) ^ 2 - x * P.f (x, eta) ^ 2
    rw [mul_pow, sq_sqrt (show 0 ≤ 2 * x by positivity)]
    ring
  · change (sqrt (2 * x) * P.f (x, eta)) ^ 2 / (2 * x) = P.f (x, eta) ^ 2
    rw [mul_pow, sq_sqrt (show 0 ≤ 2 * x by positivity),
      mul_div_cancel_left₀ _ (show 2 * x ≠ 0 by positivity)]

theorem regularDensity_integrable {D}
    (P : ProfileHistories.Profiles D) {r eta} (hp : (r, eta) ∈ D.carrier) i :
    IntegrableOn (fun x => regularDensity P (x, eta) i) (Ioc 0 r) :=
  (ProfileHistories.radial_slice_intervalIntegrable D (regularDensity_smooth P i) hp).1

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

noncomputable def shapedF : Field :=
  ShapeTransition.shapeField Xi c.shapeTime c.initialShape c.seedF

theorem shapedF_smooth : ContDiffOn ℝ ∞ c.shapedF A.referenceInput.radialDomain.carrier := by
  apply c.seedF_smooth.mul
  apply ContDiffOn.exp
  apply ContDiffOn.mul
  · exact ((ShapeTransition.radialSwitch_contDiff Xi_pos c.shapeTime_pos).comp contDiff_fst).contDiffOn
  · exact (ShapeTransition.logShape_contDiff.comp contDiff_snd).contDiffOn.sub
      (c.initialShape_smooth.comp contDiffOn_snd (fun _ hp => hp.2))

theorem restored_seed_smooth :
    ContDiffOn ℝ ∞ (restoredU c.radius c.seedU) A.referenceInput.radialDomain.carrier := by
  have hs : ContDiff ℝ ∞ (fun p : Point =>
      ShapeTransition.radialSwitch (c.radius * exp (-8)) 1 p.1) :=
    (ShapeTransition.radialSwitch_contDiff (mul_pos c.radius_pos (exp_pos _))
      (by norm_num)).comp contDiff_fst
  exact ((contDiffOn_const.sub hs.contDiffOn).mul c.seedU_smooth).add
    (hs.contDiffOn.mul (idealU_smooth.comp contDiff_snd).contDiffOn)

noncomputable def preparedDomain : ProfileHistories.RadialDomain :=
  scaledDomain A.referenceInput.radialDomain c.radius

theorem preparedDomain_nonnegative {p : Point} (hX : 0 ≤ p.1)
    (hη : p.2 ∈ ReferencePath.parameterInterval) : p ∈ c.preparedDomain.carrier := ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le (mul_nonneg c.radius_pos.le hX)), hη⟩

noncomputable def preparedProfiles : ProfileHistories.Profiles c.preparedDomain where
  f := fun p => sqrt c.radius * c.shapedF (c.radius * p.1, p.2)
  U := preparedU F A.normalization c.seedU
  f_smooth := contDiffOn_const.mul (c.shapedF_smooth.comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hp => hp))
  U_smooth := c.restored_seed_smooth.comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ => F.axisDatum_contDiff.contDiffAt

theorem preparedProfiles_E {p : Point} (hX : 0 < p.1) :
    c.preparedProfiles.E p = preparedE F A.normalization c.shapeTime c.initialShape c.seedF p := by
  change sqrt (2 * p.1) *
    (sqrt c.radius * c.shapedF (c.radius * p.1, p.2)) =
      sqrt (2 * (c.radius * p.1)) * c.shapedF (c.radius * p.1, p.2)
  rw [← mul_assoc, ← sqrt_mul (show 0 ≤ 2 * p.1 by positivity)]
  congr 2
  ring

theorem base_density_before {x} (hx : x ∈ Ioc (0 : ℝ) matchFraction) eta :
    density (fun t => baseU F A.normalization c.seedU (t, eta))
      (fun t => baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x =
        regularDensity c.preparedProfiles (x, eta) := by
  have hU : baseU F A.normalization c.seedU (x, eta) = c.preparedProfiles.U (x, eta) :=
    splice_inner _ _ hx.2
  have hE : baseE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) =
      c.preparedProfiles.E (x, eta) :=
    (splice_inner _ _ hx.2).trans (c.preparedProfiles_E hx.1).symm
  calc
    _ = density (fun t => c.preparedProfiles.U (t, eta))
        (fun t => c.preparedProfiles.E (t, eta)) x := by simp [density, hU, hE]
    _ = _ := regularDensity_eq c.preparedProfiles hx.1 eta

theorem base_density_integrable_before {eta} (hη : eta ∈ ReferencePath.parameterInterval)
    i : IntegrableOn (fun x => density
      (fun t => baseU F A.normalization c.seedU (t, eta))
      (fun t => baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i)
        (Ioc 0 matchFraction) := by
  apply IntegrableOn.congr_fun (regularDensity_integrable c.preparedProfiles
    (c.preparedDomain_nonnegative matchFraction_pos.le hη) i) _ measurableSet_Ioc
  exact fun x hx => congrArg (fun q => q i) (c.base_density_before hx eta).symm

theorem base_moments_smooth : ContDiffOn ℝ ∞ (fun eta =>
    moments (baseU F A.normalization c.seedU)
      (baseE F A.normalization c.shapeTime c.initialShape c.seedF) matchFraction eta)
        ReferencePath.parameterInterval := by
  rw [(funext (fun eta ↦ show moments (baseU F A.normalization c.seedU)
      (baseE F A.normalization c.shapeTime c.initialShape c.seedF) matchFraction eta =
        fun i => ProfileHistories.primitive (regularDensity c.preparedProfiles · i)
          (matchFraction, eta) by
          ext i
          rw [ProfileHistories.primitive, intervalIntegral.integral_of_le matchFraction_pos.le]
          apply setIntegral_congr_fun measurableSet_Ioc
          exact fun x hx => congrArg (fun q => q i) (c.base_density_before hx eta)) : (fun eta => moments (baseU F A.normalization c.seedU)
      (baseE F A.normalization c.shapeTime c.initialShape c.seedF) matchFraction eta) =
      fun eta i => ProfileHistories.primitive (regularDensity c.preparedProfiles · i)
        (matchFraction, eta))]
  apply contDiffOn_pi.2
  intro i
  exact (ProfileHistories.primitive_smooth c.preparedDomain
    (regularDensity_smooth c.preparedProfiles i)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hη => c.preparedDomain_nonnegative matchFraction_pos.le hη)

end Controls

noncomputable def idealPrefixRows (F : Profile) (r eta : ℝ) : Debt :=
  let a := idealAmplitude F eta
  let u := idealU eta
  let c0 := ∫ _x in Ioc (0 : ℝ) r, (1 : ℝ)
  let c1 := ∫ x in Ioc (0 : ℝ) r, sqrt (2 * x) * x ^ (1 / 10 : ℝ)
  let c2 := ∫ x in Ioc (0 : ℝ) r, (x ^ (1 / 10 : ℝ)) ^ 2
  let c3 := ∫ x in Ioc (0 : ℝ) r, (x ^ (1 / 10 : ℝ)) ^ 2 / x
  ![u * c0, a * c1, (u * a) * c1, u ^ 2 * c0 - (a ^ 2 / 2) * c2, (a ^ 2 / 2) * c3]

theorem outgoing_prefix_smooth (F : Profile) {r} (hr : r ≤ 1) :
    ContDiff ℝ ∞ (moments F.U F.E r ·) := by
  rw [(funext ((fun F {r : ℝ} (hr : r ≤ 1) eta ↦ show moments F.U F.E r eta = idealPrefixRows F r eta by
      rw [(show moments F.U F.E r eta = fun i => ∫ x in Ioc (0 : ℝ) r,
          ![idealU eta * 1,
            idealAmplitude F eta * (sqrt (2 * x) * x ^ (1 / 10 : ℝ)),
            (idealU eta * idealAmplitude F eta) * (sqrt (2 * x) * x ^ (1 / 10 : ℝ)),
            (idealU eta) ^ 2 * 1 - ((idealAmplitude F eta) ^ 2 / 2) * (x ^ (1 / 10 : ℝ)) ^ 2,
            ((idealAmplitude F eta) ^ 2 / 2) * ((x ^ (1 / 10 : ℝ)) ^ 2 / x)] i by
          ext i
          apply setIntegral_congr_fun measurableSet_Ioc
          intro x hx
          rcases (fun x hx => ⟨F.U_ideal eta hx.1 (hx.2.trans hr), F.E_ideal eta hx.1 (hx.2.trans hr)⟩ : ∀ x ∈ Ioc (0 : ℝ) r,
          F.U (x, eta) = idealU eta ∧ F.E (x, eta) = idealAmplitude F eta * x ^ (1 / 10 : ℝ)) x hx with ⟨hU, hE⟩
          fin_cases i <;> simp [hU, hE] <;> ring)]
      have hc0 : IntegrableOn (fun _ => (1 : ℝ)) (Ioc 0 r) := continuous_const.integrableOn_Ioc
      have hc2 : IntegrableOn (fun x => (x ^ (1 / 10 : ℝ)) ^ 2) (Ioc 0 r) :=
        ((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 10)).pow 2).integrableOn_Ioc
      ext i
      fin_cases i <;> simp only
      · exact integral_const_mul _ _
      · exact integral_const_mul _ _
      · exact integral_const_mul _ _
      · change (∫ x in Ioc (0 : ℝ) r,
                  idealU eta ^ 2 * 1 - (idealAmplitude F eta ^ 2 / 2) * (x ^ (1 / 10 : ℝ)) ^ 2) =
                idealU eta ^ 2 * (∫ _x in Ioc (0 : ℝ) r, (1 : ℝ)) -
                  (idealAmplitude F eta ^ 2 / 2) * (∫ x in Ioc (0 : ℝ) r, (x ^ (1 / 10 : ℝ)) ^ 2)
        rw [integral_sub (hc0.const_mul _) (hc2.const_mul _), integral_const_mul, integral_const_mul]
      · exact integral_const_mul _ _) F hr) : (moments F.U F.E r ·) = idealPrefixRows F r)]
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact idealU_smooth.mul contDiff_const
  · exact (idealAmplitude_smooth F).mul contDiff_const
  · exact (idealU_smooth.mul (idealAmplitude_smooth F)).mul contDiff_const
  · exact ((idealU_smooth.pow 2).mul contDiff_const).sub
            (((idealAmplitude_smooth F).pow 2).div_const 2 |>.mul contDiff_const)
  · exact (((idealAmplitude_smooth F).pow 2).div_const 2).mul contDiff_const

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

theorem debt_smooth : ContDiffOn ℝ ∞ c.debt ReferencePath.parameterInterval :=
  (outgoing_prefix_smooth F matchFraction_lt_one.le).contDiffOn.sub c.base_moments_smooth

theorem moments_at_match
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {eta} (hη : eta ∈ ReferencePath.parameterInterval) (hs : SmallDebt F c.debt eta) :
    moments c.normalizedU c.normalizedE matchFraction eta = moments F.U F.E matchFraction eta :=
  joined_moments_at_match F A.normalization_pos c.shapeTime_pos hsep c.initialShape c.seedF c.seedU
    eta hs (c.held_on_patch hsep hη) (c.base_density_integrable_before hη)

end Controls

/-! ## Smooth gluing on a genuine overlap -/

theorem splice_smoothOn {V} (hV : IsOpen V) {r b} (hr : 0 < r)
    (hrb : r < b) {inner outer : Field} (hi : ContDiffOn ℝ ∞ inner V)
    (ho : ContDiffOn ℝ ∞ outer (V ∩ {p | 0 < p.1}))
    (he : ∀ p ∈ V, r < p.1 → p.1 < b → inner p = outer p) :
    ContDiffOn ℝ ∞ (splice r inner outer) V := by
  intro p hp
  by_cases hb : p.1 < b
  · apply ((hi.contDiffAt (hV.mem_nhds hp)).congr_of_eventuallyEq _).contDiffWithinAt
    filter_upwards [hV.mem_nhds hp, continuousAt_fst.eventually (Iio_mem_nhds hb)] with q hq hqb
    by_cases hqr : q.1 ≤ r
    · exact splice_inner _ _ hqr
    · exact (splice_outer _ _ (lt_of_not_ge hqr)).trans (he q hq (lt_of_not_ge hqr) hqb).symm
  · have hpr : r < p.1 := hrb.trans_le (le_of_not_gt hb)
    have hop : IsOpen (V ∩ {q | 0 < q.1}) :=
      hV.inter (isOpen_lt continuous_const continuous_fst)
    apply ((ho.contDiffAt (hop.mem_nhds ⟨hp, hr.trans hpr⟩)).congr_of_eventuallyEq _).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hpr)] with q hq
    exact splice_outer _ _ hq

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

theorem prepared_overlap
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {x eta} (hx : matchFraction ≤ x) (hx1 : x ≤ 1)
    (hη : eta ∈ ReferencePath.parameterInterval) :
    c.preparedProfiles.U (x, eta) = F.U (x, eta) ∧
      c.preparedProfiles.E (x, eta) = F.E (x, eta) := by
  have hx0 := matchFraction_pos.trans_le hx
  have hxs : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ x :=
    hsep.trans ((exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -5)).trans hx)
  constructor
  have preparedProfiles_U (p : Point) :
      c.preparedProfiles.U p = preparedU F A.normalization c.seedU p := rfl
  · rw [preparedProfiles_U, preparedU_ideal F A.normalization_pos
      ((exp_le_exp.2 (by norm_num : (-7 : ℝ) ≤ -5)).trans hx)]
    exact (F.U_ideal eta hx0 hx1).symm
  · rw [c.preparedProfiles_E hx0, preparedE_ideal F A.normalization_pos c.shapeTime_pos hxs
      c.initialShape c.seedF eta (c.seedF_held (c.shape_clock_after_Xi hxs) hη)]
    exact (F.E_ideal eta hx0 hx1).symm

noncomputable def baseRegularF : Field :=
  splice matchFraction c.preparedProfiles.f (fun p => F.E p / sqrt (2 * p.1))

theorem baseRegularF_smooth
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8)) :
    ContDiffOn ℝ ∞ c.baseRegularF c.preparedDomain.carrier := by
  apply splice_smoothOn c.preparedDomain.isOpen matchFraction_pos
    (exp_lt_exp.2 (by norm_num : (-5 : ℝ) < -4)) c.preparedProfiles.f_smooth
  · exact (F.E_contDiffOn.mono (fun _ hp => ⟨hp.2, mem_univ _⟩)).div
      ((contDiffOn_const.mul contDiffOn_fst).sqrt
        (fun p hp => (mul_pos (by norm_num : (0 : ℝ) < 2) hp.2).ne'))
      (fun p hp => (sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hp.2)).ne')
  · intro p hp hpr hpb
    have hx := matchFraction_pos.trans hpr
    have hp1 : p.1 ≤ 1 := hpb.le.trans
      (exp_le_one_iff.2 (by norm_num : (-4 : ℝ) ≤ 0))
    apply (eq_div_iff (sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne').2
    simpa [ProfileHistories.Profiles.E, mul_comm] using
      (c.prepared_overlap hsep hpr.le hp1 hp.2).2

theorem baseU_smooth
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8)) :
    ContDiffOn ℝ ∞ (baseU F A.normalization c.seedU) c.preparedDomain.carrier := by
  apply splice_smoothOn c.preparedDomain.isOpen matchFraction_pos
    (exp_lt_exp.2 (by norm_num : (-5 : ℝ) < -4)) c.preparedProfiles.U_smooth
  · exact F.U_contDiffOn.mono (fun _ hp => ⟨hp.2, mem_univ _⟩)
  · intro p hp hpr hpb
    exact (c.prepared_overlap hsep hpr.le
      (hpb.le.trans (exp_le_one_iff.2 (by norm_num : (-4 : ℝ) ≤ 0))) hp.2).1

noncomputable def baseProfiles
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8)) :
    ProfileHistories.Profiles c.preparedDomain where
  f := c.baseRegularF
  U := baseU F A.normalization c.seedU
  f_smooth := c.baseRegularF_smooth hsep
  U_smooth := c.baseU_smooth hsep
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ => F.axisDatum_contDiff.contDiffAt

theorem baseProfiles_E
    hsep
    {p : Point} (hX : 0 < p.1) :
    (c.baseProfiles hsep).E p = baseE F A.normalization c.shapeTime c.initialShape c.seedF p := by
  by_cases hp : p.1 ≤ matchFraction <;> change sqrt (2 * p.1) * c.baseRegularF p = _
  · rw [baseRegularF, splice_inner _ _ hp]
    exact (c.preparedProfiles_E hX).trans (splice_inner _ _ hp).symm
  · rw [baseRegularF, splice_outer _ _ (lt_of_not_ge hp), baseE,
          splice_outer _ _ (lt_of_not_ge hp), mul_div_cancel₀ _
          (sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne']

theorem base_density_integrable
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {r eta} (hr : 0 ≤ r) (hη : eta ∈ ReferencePath.parameterInterval) i :
    IntegrableOn (fun x => density (fun t => baseU F A.normalization c.seedU (t, eta))
      (fun t => baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i) (Ioc 0 r) := by
  apply IntegrableOn.congr_fun (regularDensity_integrable (c.baseProfiles hsep)
    (c.preparedDomain_nonnegative hr hη) i) _ measurableSet_Ioc
  exact fun x hx => congrArg (fun q => q i) ((fun {x : ℝ} hx ↦ show density (fun t => baseU F A.normalization c.seedU (t, eta))
   (fun t => baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x =
   regularDensity (c.baseProfiles hsep) (x, eta) by
      have he := regularDensity_eq (c.baseProfiles hsep) hx eta
      simp [density, c.baseProfiles_E hsep (p := (x, eta)) hx] at he ⊢
      exact he) hx.1).symm

theorem baseE_smoothAt
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval) :
    ContDiffAt ℝ ∞ (baseE F A.normalization c.shapeTime c.initialShape c.seedF) p := by
  have hs := (c.baseRegularF_smooth hsep).contDiffAt
    (c.preparedDomain.isOpen.mem_nhds (c.preparedDomain_nonnegative hX.le hη))
  apply (((contDiffAt_const.mul contDiffAt_fst).sqrt (show 2 * p.1 ≠ 0 by positivity)).mul hs : ContDiffAt ℝ ∞ (c.baseProfiles hsep).E p).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX)] with q hq
  exact (c.baseProfiles_E hsep hq).symm

theorem coefficients_smoothAt {eta} (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) : ContDiffAt ℝ ∞ (resetCoefficients F c.debt) eta := (resetSolver.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs))).comp eta ((FiveProfileMoments.normalizedDebt_contDiffOn (idealAmplitude_smooth F).contDiffOn
      idealU_smooth.contDiffOn c.debt_smooth (fun e _ => (idealAmplitude_pos F e).ne')).contDiffAt
        (ReferencePath.parameterInterval_open.mem_nhds hη))

end Controls

theorem correction_smoothAt {n} P
    {coef : ℝ → Fin n → ℝ} {p : Point} (hc : ContDiffAt ℝ ∞ coef p.2) :
    ContDiffAt ℝ ∞ (fun q => FiveProfileMoments.correction P (coef q.2) q.1) p := by
  apply ContDiffAt.sum
  intro i _
  exact ((contDiffAt_pi.1 hc i).comp p contDiffAt_snd).mul
    ((FiveProfileMoments.bump_contDiff P i).contDiffAt.comp p contDiffAt_fst)

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

theorem normalizedU_smoothAt
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p : Point} (hp : p ∈ c.preparedDomain.carrier) (hs : SmallDebt F c.debt p.2) :
    ContDiffAt ℝ ∞ c.normalizedU p := by
  have hb := (c.baseU_smooth hsep).contDiffAt (c.preparedDomain.isOpen.mem_nhds hp)
  have hc := c.coefficients_smoothAt hp.2 hs
  exact hb.add (((idealAmplitude_smooth F).contDiffAt.comp p contDiffAt_snd).mul
    (correction_smoothAt resetPatch.leftHalf (p := p) hc.fst))

theorem U_smoothAt
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p : Point} (hp : p ∈ A.referenceInput.radialDomain.carrier) (hs : SmallDebt F c.debt p.2) :
    ContDiffAt ℝ ∞ c.U p := by
  have hq : (p.1 / c.radius, p.2) ∈ c.preparedDomain.carrier := by
    change (c.radius * (p.1 / c.radius), p.2) ∈ A.referenceInput.radialDomain.carrier
    simpa [mul_div_cancel₀ _ c.radius_pos.ne', Prod.eta] using hp
  exact (c.normalizedU_smoothAt hsep hq hs).comp p
    ((contDiffAt_fst.div_const c.radius).prodMk contDiffAt_snd)

theorem E_smoothAt
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt p.2) : ContDiffAt ℝ ∞ c.E p := ((fun {p : Point} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
   (hs : SmallDebt F c.debt p.2) ↦ show ContDiffAt ℝ ∞ c.normalizedE p by
      have hc := c.coefficients_smoothAt hη hs
      exact (c.baseE_smoothAt hsep hX hη).add
        (((idealAmplitude_smooth F).contDiffAt.comp p contDiffAt_snd).mul
          (correction_smoothAt resetPatch.rightHalf (p := p) hc.snd))) (p := (p.1 / c.radius, p.2)) (div_pos hX c.radius_pos) hη hs).comp p
    ((contDiffAt_fst.div_const c.radius).prodMk contDiffAt_snd)

theorem f_smoothAt
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p : Point} (hp : p ∈ A.referenceInput.radialDomain.carrier) (hs : SmallDebt F c.debt p.2) :
    ContDiffAt ℝ ∞ c.f p := by
  by_cases hX : 0 < p.1
  · have hA : ContDiffAt ℝ ∞ (fun q => sqrt (2 * q.1)) p :=
      (contDiffAt_const.mul contDiffAt_fst).sqrt (show 2 * p.1 ≠ 0 by positivity)
    apply ((c.E_smoothAt hsep hX hp.2 hs).div hA
      (sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne').congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX)] with q hq
    apply (eq_div_iff (sqrt_pos.2 (show 0 < 2 * q.1 by positivity)).ne').2
    simpa [mul_comm] using (c.E_eq_sqrt_mul_f hsep hq).symm
  · have hB : p.1 < Xi := (le_of_not_gt hX).trans_lt Xi_pos
    apply (c.seedF_smooth.contDiffAt (A.referenceInput.radialDomain.isOpen.mem_nhds hp)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hB)] with q hq
    exact c.f_before_Xi hq.le

theorem preparedE_positive {p} (hX : 0 < p.1)
    (hη : p.2 ∈ ReferencePath.parameterInterval) :
    0 < preparedE F A.normalization c.shapeTime c.initialShape c.seedF p := by
  have hRX := mul_pos c.radius_pos hX
  exact mul_pos (sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 2) hRX)) (mul_pos (c.seedF_positive hη hRX.le) (exp_pos _) : 0 < c.shapedF (c.radius * p.1, p.2))

theorem normalizedE_positive
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt p.2) : 0 < c.normalizedE p := by
  by_cases hA : p.1 ∈ Ioo resetPatch.left resetPatch.right
  · have hb := baseE_ideal F A.normalization_pos c.shapeTime_pos hsep c.initialShape c.seedF p.2
      (c.held_on_patch hsep hη) p.1 hA
    have hC := resetSolver.positive _ (mem_ball_zero_iff.2 hs) p.1 hX
    change 0 < baseE F A.normalization c.shapeTime c.initialShape c.seedF p +
      idealAmplitude F p.2 * FiveProfileMoments.e resetPatch (resetCoefficients F c.debt p.2) p.1
    rw [show baseE F A.normalization c.shapeTime c.initialShape c.seedF p =
        idealAmplitude F p.2 * p.1 ^ (1 / 10 : ℝ) from hb]
    rw [← mul_add]
    exact mul_pos (idealAmplitude_pos F p.2) hC
  · have he := (corrected_unchanged F (baseU F A.normalization c.seedU)
      (baseE F A.normalization c.shapeTime c.initialShape c.seedF) c.debt p hA).2
    change 0 < correctedE F (baseE F A.normalization c.shapeTime c.initialShape c.seedF) c.debt p
    rw [he]
    by_cases hB : p.1 ≤ matchFraction
    · rw [baseE, splice_inner _ _ hB]
      exact c.preparedE_positive hX hη
    · rw [baseE, splice_outer _ _ (lt_of_not_ge hB)]
      exact F.E_pos p

theorem E_positive
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {p} (hX : 0 < p.1) (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt p.2) : 0 < c.E p :=
  c.normalizedE_positive hsep (div_pos hX c.radius_pos) hη hs

end Controls

theorem outgoing_density_integrable (F : Profile) eta r i :
    IntegrableOn (fun x => density (fun t => F.U (t, eta)) (fun t => F.E (t, eta)) x i)
      (Ioc 0 r) := by
  fin_cases i
  · exact (F.mass_integrable eta).mono_set (fun _ hx => hx.1)
  · exact (by
      have hA : ∀ r, r ≤ 1 → IntegrableOn (fun x => F.H (x, eta)) (Ioc 0 r) := by
        intro s hs
        have hg : Continuous (fun x => sqrt (2 * x) *
            (idealAmplitude F eta * x ^ (1 / 10 : ℝ))) :=
          (continuous_sqrt.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.mul (continuous_rpow_const (by norm_num)))
        apply IntegrableOn.congr_fun hg.integrableOn_Ioc _ measurableSet_Ioc
        intro x hx
        simp [Profile.H, F.E_ideal eta hx.1 (hx.2.trans hs), idealAmplitude]
      by_cases hr : r ≤ 1
      · exact hA r hr
      · have hc : ContinuousOn (fun x => F.H (x, eta)) (Icc (1 : ℝ) r) :=
          F.H_contDiffOn.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, mem_univ _⟩)
        rw [← Ioc_union_Ioc_eq_Ioc zero_le_one (le_of_not_ge hr)]
        exact (hA 1 le_rfl).union (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  · apply IntegrableOn.congr_fun ((F.angular_integrable eta).mono_set (fun _ hx => hx.1))
      _ measurableSet_Ioc
    intro x _
    change (sqrt (2 * x) * F.E (x, eta)) * F.U (x, eta) =
      F.U (x, eta) * sqrt (2 * x) * F.E (x, eta)
    ring
  · exact (F.energy_integrable eta).mono_set (fun _ hx => hx.1)
  · apply IntegrableOn.congr_fun
      (((F.canonicalKernel_integrable eta).mono_set (fun _ hx => hx.1)).div_const 2) _ measurableSet_Ioc
    intro x _
    change (F.E (x, eta) ^ 2 / x) / 2 = F.E (x, eta) ^ 2 / (2 * x)
    rw [div_div, mul_comm x 2]

noncomputable def dilateField (R : ℝ) (f : Field) (p : Point) : ℝ := f (p.1 / R, p.2)
noncomputable def dilationFactor (R : ℝ) : Debt := ![R, R * sqrt R, R * sqrt R, R, 1]

theorem density_dilate R (hR : 0 < R) U E eta {x} (hx : 0 < x)
    i :
    R * density (fun t => dilateField R U (t, eta)) (fun t => dilateField R E (t, eta)) (R * x) i =
      dilationFactor R i * density (fun t => U (t, eta)) (fun t => E (t, eta)) x i := by
  have hd : R * x / R = x := mul_div_cancel_left₀ x hR.ne'
  have hs : sqrt (2 * (R * x)) = sqrt R * sqrt (2 * x) := by
    rw [show 2 * (R * x) = R * (2 * x) by ring, sqrt_mul hR.le]
  fin_cases i <;> simp [dilateField, dilationFactor, hd, hs] <;> field_simp [hR.ne', hx.ne']

theorem moments_dilate R (hR : 0 < R) U E X eta :
    moments (dilateField R U) (dilateField R E) X eta =
      fun i => dilationFactor R i * moments U E (X / R) eta i := by
  ext i
  unfold moments
  rw [← OutgoingDilation.image_mul_Ioc R X hR]
  have hd : ∀ x ∈ Ioc (0 : ℝ) (X / R),
      HasDerivWithinAt (fun x => R * x) R (Ioc 0 (X / R)) x := by
    intro x _
    simpa [mul_one, id_eq] using ((hasDerivAt_id x).const_mul R).hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd
    (fun _ _ _ _ h => mul_left_cancel₀ hR.ne' h), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simpa [abs_of_pos hR, smul_eq_mul] using density_dilate R hR U E eta hx.1 i

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

theorem normalized_moments
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {r eta} (hr : matchFraction ≤ r) (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) :
    moments c.normalizedU c.normalizedE r eta = moments F.U F.E r eta :=
  joined_moments F A.normalization_pos c.shapeTime_pos hr hsep c.initialShape c.seedF c.seedU eta hs
    (c.held_on_patch hsep hη)
    (c.base_density_integrable hsep (matchFraction_pos.le.trans hr) hη)
    (outgoing_density_integrable F eta r)

theorem physical_moments
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {X eta} (hX : c.radius * matchFraction ≤ X) (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) :
    moments c.U c.E X eta = moments (OutgoingDilation.U F c.radius) (OutgoingDilation.E F c.radius) X eta := by
  change moments (dilateField c.radius c.normalizedU) (dilateField c.radius c.normalizedE) X eta =
    moments (dilateField c.radius F.U) (dilateField c.radius F.E) X eta
  rw [moments_dilate c.radius c.radius_pos, moments_dilate c.radius c.radius_pos,
    c.normalized_moments hsep ((le_div_iff₀ c.radius_pos).2 (by simpa [mul_comm] using hX)) hη hs]

theorem physical_mass_after
    (hsep : ShapeTransition.separation c.shapeTime A.normalization F.data.core.P ≤ exp (-8))
    {X eta} (hX : c.radius * matchFraction ≤ X) (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) :
    (∫ x in Ioc 0 X, c.U (x, eta)) = OutgoingDilation.M F c.radius eta X :=
  congrArg (fun q => q 0) (c.physical_moments hsep hX hη hs)

end Controls

theorem prefix_integral_split {f : ℝ → ℝ} {r b} (hr : 0 ≤ r) (hrb : r ≤ b)
    (hf : IntegrableOn f (Ioc 0 b)) :
    (∫ x in Ioc 0 b, f x) = (∫ x in Ioc 0 r, f x) + ∫ x in Ioc r b, f x := by simp [← Ioc_union_Ioc_eq_Ioc hr hrb, Ioc_union_Ioc_eq_Ioc, setIntegral_union, Ioc_disjoint_Ioc_of_le, le_rfl, measurableSet_Ioc, hf.mono_set, Ioc_subset_Ioc_right, hr.trans_lt]

theorem moment_difference_split U E V G eta {r b} (hr : 0 ≤ r)
    (hrb : r ≤ b)
    (hU : ∀ i, IntegrableOn
      (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x i) (Ioc 0 b))
    (hV : ∀ i, IntegrableOn
      (fun x => density (fun t => V (t, eta)) (fun t => G (t, eta)) x i) (Ioc 0 b)) :
    moments U E b eta - moments V G b eta = moments U E r eta - moments V G r eta +
      fun i => ∫ x in Ioc r b, density (fun t => U (t, eta)) (fun t => E (t, eta)) x i -
        density (fun t => V (t, eta)) (fun t => G (t, eta)) x i := by
  ext i
  dsimp only [moments, Pi.sub_apply, Pi.add_apply]
  rw [prefix_integral_split hr hrb (hU i), prefix_integral_split hr hrb (hV i),
    integral_sub ((hU i).mono_set (fun _ hx => ⟨hr.trans_lt hx.1, hx.2⟩))
      ((hV i).mono_set (fun _ hx => ⟨hr.trans_lt hx.1, hx.2⟩))]
  ring

noncomputable def manuscriptIdealRows (F : Profile) (r eta : ℝ) : Debt :=
  ![ShapeTransition.idealM idealU r eta, ShapeTransition.idealI (idealAmplitude F) r eta,
    ShapeTransition.idealJ idealU (idealAmplitude F) r eta,
    ShapeTransition.idealS idealU (idealAmplitude F) r eta,
    ShapeTransition.idealP (idealAmplitude F) r eta]

theorem ideal_rows_moments F {r} (hr : 0 ≤ r) eta :
    moments (idealU ·.2) (idealE F) r eta = manuscriptIdealRows F r eta := by
  rcases ShapeTransition.ideal_rows_are_integrals hr idealU (idealAmplitude F) eta with
    ⟨hM, hI, hJ, hS, hP⟩
  ext i
  fin_cases i
  · simp [moments, density, manuscriptIdealRows, idealU,
      intervalIntegral.integral_of_le hr] at hM ⊢
    exact hM.symm
  · simp [moments, density, manuscriptIdealRows, idealE,
      intervalIntegral.integral_of_le hr] at hI ⊢
    exact hI.symm
  · simp [moments, manuscriptIdealRows, idealE,
      intervalIntegral.integral_of_le hr] at hJ ⊢
    exact hJ.symm
  · simp [moments, manuscriptIdealRows, idealE,
      intervalIntegral.integral_of_le hr] at hS ⊢
    exact hS.symm
  · simp [moments, density, manuscriptIdealRows, idealE,
      intervalIntegral.integral_of_le hr] at hP ⊢
    exact hP.symm

theorem outgoing_manuscript_rows F {r} (hr : 0 ≤ r) (hr1 : r ≤ 1) eta :
    moments F.U F.E r eta = manuscriptIdealRows F r eta := by
  rw [← ideal_rows_moments F hr eta]
  ext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp [density, F.U_ideal eta hx.1 (hx.2.trans hr1),
    F.E_ideal eta hx.1 (hx.2.trans hr1), idealU, idealE, idealAmplitude]

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

noncomputable def separation : ℝ := ShapeTransition.separation c.shapeTime A.normalization F.data.core.P
noncomputable def rawU : Field := ShapeTransition.scaledFamily c.radius c.seedU
noncomputable def rawF : Field := ShapeTransition.scaledFamily c.radius c.shapedF
noncomputable def rawRows (r eta : ℝ) : Debt :=
  ![ShapeTransition.rowM c.rawU r eta, ShapeTransition.rowI c.radius c.rawF r eta,
    ShapeTransition.rowJ c.radius c.rawU c.rawF r eta,
    ShapeTransition.rowS c.radius c.rawU c.rawF r eta, ShapeTransition.rowP c.radius c.rawF r eta]
noncomputable def restoreRows (r b eta : ℝ) : Debt :=
  ![ShapeTransition.restoreDebtM c.initialAxial r b eta, 0,
    ShapeTransition.restoreDebtJ c.initialAxial (idealAmplitude F) r b eta,
    ShapeTransition.restoreDebtS c.initialAxial r b eta, 0]
noncomputable def manuscriptDebt (eta : ℝ) : Debt :=
  ![ShapeTransition.resetDebtM c.rawU c.initialAxial c.separation matchFraction eta,
    ShapeTransition.resetDebtI c.radius c.rawF (idealAmplitude F) c.separation eta,
    ShapeTransition.resetDebtJ c.radius c.rawU c.rawF c.initialAxial (idealAmplitude F)
      c.separation matchFraction eta,
    ShapeTransition.resetDebtS c.radius c.rawU c.rawF c.initialAxial (idealAmplitude F)
      c.separation matchFraction eta,
    ShapeTransition.resetDebtP c.radius c.rawF (idealAmplitude F) c.separation eta]

theorem separation_pos : 0 < c.separation :=
  ShapeTransition.separation_pos c.shapeTime A.normalization_pos F.data.core.P_pos

theorem rawE_eq (p : Point) :
    ShapeTransition.scaledE c.radius c.rawF p =
      preparedE F A.normalization c.shapeTime c.initialShape c.seedF p := by simp [ShapeTransition.scaledE, rawF, ShapeTransition.scaledFamily, preparedE, radius, shapedF, mul_assoc]

theorem rawRows_eq_moments {r} (hr : 0 ≤ r) eta :
    c.rawRows r eta = moments c.rawU (ShapeTransition.scaledE c.radius c.rawF) r eta := by
  ext i
  fin_cases i <;> simp [rawRows, ShapeTransition.rowM, ShapeTransition.rowI,
    ShapeTransition.rowJ, ShapeTransition.rowS, ShapeTransition.rowP,
    moments, intervalIntegral.integral_of_le hr] <;> rfl

theorem base_prefix_before_restore {r} (hr : 0 ≤ r) (hr8 : r ≤ exp (-8)) eta :
    moments (baseU F A.normalization c.seedU)
      (baseE F A.normalization c.shapeTime c.initialShape c.seedF) r eta = c.rawRows r eta := by
  rw [c.rawRows_eq_moments hr]
  ext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hxc : x ≤ matchFraction := hx.2.trans (hr8.trans
    (exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -5)))
  have hE : baseE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) =
      ShapeTransition.scaledE c.radius c.rawF (x, eta) :=
    (splice_inner _ _ hxc).trans (c.rawE_eq (x, eta)).symm
  simp [density, (show baseU F A.normalization c.seedU (x, eta) = c.rawU (x, eta) by
      rw [baseU, splice_inner _ _ hxc]
      exact restoredU_before c.radius_pos
        (mul_le_mul_of_nonneg_left (hx.2.trans hr8) c.radius_pos.le) c.seedU eta), hE]

theorem base_restore_segment {x eta} (hx : c.separation ≤ x) (hxb : x ≤ matchFraction)
    (hη : eta ∈ ReferencePath.parameterInterval) :
    baseU F A.normalization c.seedU (x, eta) = ShapeTransition.restore c.initialAxial (log x, eta) ∧
    baseE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) = idealE F (x, eta) := by
  have hx0 := c.separation_pos.trans_le hx
  have hXi := c.shape_clock_after_Xi hx
  constructor
  · rw [baseU, splice_inner _ _ hxb]
    change restoredU c.radius c.seedU (c.radius * x, eta) = _
    rw [restoredU_scaled c.radius_pos hx0, c.seedU_held hXi hη]
    rfl
  · rw [baseE, splice_inner _ _ hxb]
    exact preparedE_ideal F A.normalization_pos c.shapeTime_pos hx c.initialShape c.seedF eta
      (c.seedF_held hXi hη)

theorem base_restore_difference {x eta} (hx : c.separation ≤ x) (hxb : x ≤ matchFraction)
    (hη : eta ∈ ReferencePath.parameterInterval) :
    density (fun t => baseU F A.normalization c.seedU (t, eta))
      (fun t => baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x -
        density (fun t => F.U (t, eta)) (fun t => F.E (t, eta)) x =
      ![ShapeTransition.restoreDefect c.initialAxial (x, eta), 0,
        ShapeTransition.restoreDensityJ c.initialAxial (idealAmplitude F) (x, eta),
        ShapeTransition.restoreDensityS c.initialAxial (x, eta), 0] := by
  rcases c.base_restore_segment hx hxb hη with ⟨hU, hE⟩
  have hx0 := c.separation_pos.trans_le hx
  have hx1 := hxb.trans matchFraction_lt_one.le
  ext i
  fin_cases i <;> simp [hU, hE, F.U_ideal eta hx0 hx1, F.E_ideal eta hx0 hx1,
    idealE, idealAmplitude, ShapeTransition.restoreDefect, ShapeTransition.restoreDensityJ,
    ShapeTransition.restoreDensityS] <;> ring

theorem restoreRows_eq_integral {eta} (hη : eta ∈ ReferencePath.parameterInterval)
    (hsep : c.separation ≤ exp (-8)) :
    c.restoreRows c.separation matchFraction eta = fun i => ∫ x in Ioc c.separation matchFraction,
      density (fun t => baseU F A.normalization c.seedU (t, eta))
        (fun t => baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i -
          density (fun t => F.U (t, eta)) (fun t => F.E (t, eta)) x i := by
  rw [(show (fun i => ∫ x in Ioc c.separation matchFraction,
      density (fun t => baseU F A.normalization c.seedU (t, eta))
        (fun t => baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i -
          density (fun t => F.U (t, eta)) (fun t => F.E (t, eta)) x i) =
      fun i => ∫ x in Ioc c.separation matchFraction,
        ![ShapeTransition.restoreDefect c.initialAxial (x, eta), 0,
          ShapeTransition.restoreDensityJ c.initialAxial (idealAmplitude F) (x, eta),
          ShapeTransition.restoreDensityS c.initialAxial (x, eta), 0] i by
      ext i
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact congrArg (fun q => q i) (c.base_restore_difference hx.1.le hx.2 hη))]
  ext i
  fin_cases i <;> simp [restoreRows, ShapeTransition.restoreDebtM, ShapeTransition.restoreDebtJ,
    ShapeTransition.restoreDebtS, intervalIntegral.integral_of_le (hsep.trans (exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -5)) : c.separation ≤ matchFraction)]

theorem debt_eq_negative_manuscriptDebt
    (hsep : c.separation ≤ exp (-8)) {eta} (hη : eta ∈ ReferencePath.parameterInterval) :
    c.debt eta = -c.manuscriptDebt eta := by
  have hrb : c.separation ≤ matchFraction := hsep.trans
    (exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -5))
  have hd := moment_difference_split (baseU F A.normalization c.seedU)
    (baseE F A.normalization c.shapeTime c.initialShape c.seedF) F.U F.E eta
    c.separation_pos.le hrb (c.base_density_integrable hsep matchFraction_pos.le hη)
    (outgoing_density_integrable F eta matchFraction)
  rw [c.base_prefix_before_restore c.separation_pos.le hsep,
    outgoing_manuscript_rows F c.separation_pos.le (hrb.trans matchFraction_lt_one.le),
    ← c.restoreRows_eq_integral hη hsep] at hd
  have hA : c.debt eta = -(c.rawRows c.separation eta - manuscriptIdealRows F c.separation eta +
      c.restoreRows c.separation matchFraction eta) := by
    change _ - _ = _
    rw [← hd]
    abel
  rw [hA]
  congr 1
  ext i
  fin_cases i <;> simp [manuscriptDebt, rawRows, restoreRows,
    ShapeTransition.resetDebtM, ShapeTransition.resetDebtI, ShapeTransition.resetDebtJ,
    ShapeTransition.resetDebtS, ShapeTransition.resetDebtP] <;> rfl

end Controls

/-! ## The actual smooth profiles and their canonical pressure -/

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

theorem normalizedDebt_smooth :
    ContDiffOn ℝ ∞ (normalizedDebt F c.debt) ReferencePath.parameterInterval :=
  FiveProfileMoments.normalizedDebt_contDiffOn (idealAmplitude_smooth F).contDiffOn
    idealU_smooth.contDiffOn c.debt_smooth (fun e _ => (idealAmplitude_pos F e).ne')

/-- Smallness is a transparent test on the already constructed debt. Its
strict sublevel set is open, so successful repair gives ordinary smoothness. -/
noncomputable def admissibleDomain : ProfileHistories.RadialDomain where
  carrier := {p | p ∈ A.referenceInput.radialDomain.carrier ∧ SmallDebt F c.debt p.2}
  isOpen := by
    apply isOpen_iff_mem_nhds.2
    intro p hp
    have hn : ContinuousAt (fun q => ‖normalizedDebt F c.debt q.2‖) p :=
      ((c.normalizedDebt_smooth.contDiffAt
        (ReferencePath.parameterInterval_open.mem_nhds hp.1.2)).continuousAt.norm).comp continuousAt_snd
    filter_upwards [A.referenceInput.radialDomain.isOpen.mem_nhds hp.1,
      hn.eventually (Iio_mem_nhds hp.2)] with q hq hqn
    exact ⟨hq, hqn⟩
  scale_mem := by
    intro p hp t ht
    exact ⟨A.referenceInput.radialDomain.scale_mem p hp.1 t ht, hp.2⟩

theorem admissible_nonnegative {p : Point} (hX : 0 ≤ p.1)
    (hη : p.2 ∈ ReferencePath.parameterInterval) (hs : SmallDebt F c.debt p.2) :
    p ∈ c.admissibleDomain.carrier :=
  ⟨⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le hX), hη⟩, hs⟩

noncomputable def profiles
    (hsep : c.separation ≤ exp (-8)) : ProfileHistories.Profiles c.admissibleDomain where
  f := c.f
  U := c.U
  f_smooth := fun _ hp => (c.f_smoothAt hsep hp.1 hp.2).contDiffWithinAt
  U_smooth := fun _ hp => (c.U_smoothAt hsep hp.1 hp.2).contDiffWithinAt
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ => F.axisDatum_contDiff.contDiffAt

theorem profiles_E hsep {p : Point} (hX : 0 < p.1) :
    (c.profiles hsep).E p = c.E p := (c.E_eq_sqrt_mul_f hsep hX).symm

theorem physical_density_eq hsep
    {x} (hx : 0 < x) eta :
    density (fun t => c.U (t, eta)) (fun t => c.E (t, eta)) x =
      regularDensity (c.profiles hsep) (x, eta) := by
  have h := regularDensity_eq (c.profiles hsep) hx eta
  simp [density, c.profiles_E hsep (p := (x, eta)) hx] at h ⊢
  exact h

theorem physical_density_integrable (hsep : c.separation ≤ exp (-8))
    {r eta} (hr : 0 ≤ r) (hη : eta ∈ ReferencePath.parameterInterval)
    (hs : SmallDebt F c.debt eta) i :
    IntegrableOn (fun x => density (fun t => c.U (t, eta)) (fun t => c.E (t, eta)) x i) (Ioc 0 r) := by
  apply IntegrableOn.congr_fun (regularDensity_integrable (c.profiles hsep)
    (c.admissible_nonnegative hr hη hs) i) _ measurableSet_Ioc
  exact fun x hx => congrArg (fun q => q i) (c.physical_density_eq hsep hx.1 eta).symm

end Controls

theorem global_integral_replace {f g : ℝ → ℝ} {a} (ha : 0 ≤ a)
    (hf : IntegrableOn f (Ioc 0 a)) (hg : IntegrableOn g (Ioi 0))
    (head : (∫ x in Ioc 0 a, f x) = ∫ x in Ioc 0 a, g x)
    (tail : ∀ x, a < x → f x = g x) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi 0, f x) = ∫ x in Ioi 0, g x := by
  have hft : IntegrableOn f (Ioi a) := by
    apply IntegrableOn.congr_fun (hg.mono_set (fun _ hx => ha.trans_lt hx)) _ measurableSet_Ioi
    exact fun x hx => (tail x hx).symm
  have hfa : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi ha]
    exact hf.union hft
  have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (f := fun x => f x - g x) (μ := volume) measurableSet_Ioi
    (show Ioc (0 : ℝ) a ⊆ Ioi 0 from fun _ hx => hx.1) (by
      intro x hx
      have hax : a < x := lt_of_not_ge (hx.2 ⟨hx.1, ·⟩)
      change f x - g x = 0
      rw [tail x hax, sub_self])
  rw [integral_sub hfa hg, integral_sub hf (hg.mono_set (fun _ hx => hx.1)), head, sub_self,
    sub_eq_zero] at he
  exact ⟨hfa, he⟩

theorem canonical_past_identity {k : ℝ → ℝ} (hk : IntegrableOn k (Ioi 0))
    {X} (hX : 0 ≤ X) :
    -(∫ x in Ioi 0, k x) + (∫ x in Ioc 0 X, k x) = -(∫ x in Ioi X, k x) := by grind [Ioc_union_Ioi_eq_Ioi hX, setIntegral_union, disjoint_left, not_lt, measurableSet_Ioi, hk.mono_set, hX.trans_lt, Ioc_union_Ioi_eq_Ioi]

noncomputable def halfKernel (E : Field) (eta x : ℝ) : ℝ := E (x, eta) ^ 2 / (2 * x)

theorem halfKernel_eq E eta x :
    halfKernel E eta x = (E (x, eta) ^ 2 / x) / 2 := by
  unfold halfKernel
  rw [div_div, mul_comm x 2]

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

end Controls

/-! ## Keeping the actual continuation witness -/

noncomputable def AxisStage.ofEntrance {F : Profile} {j : ℝ}
    (hj : NaturalAxisData.SmallParameters F.data.h j) (prep : AxisPreparation F j)
    (Λ C : ℝ) (hΛ : prep.scaleBound ≤ Λ)
    (hC : NaturalEntrance.entranceNormalization prep.inputs Λ prep.delta ≤ C)
    (E : NaturalEntrance.EntranceProfile prep.inputs Λ C) : AxisStage F :=
  ⟨j, hj, prep, Λ, C, hΛ, hC, E⟩

noncomputable def Controls.ofContinuation {F : Profile} (A : AxisStage F) {N : ℕ} {eps : ℝ}
    (w : ActivationContinuation.ContinuationWitness A.natural A.scale_pos A.small
      F.axisDatum_contDiff N eps) (T : ℝ) (hT : 0 < T) : Controls A where
  referenceWidth := w.parameters.refTime
  referenceWidth_pos := w.parameters.refTime_pos
  referenceWidth_small := w.parameters.refTime_bound
  activationTime := w.parameters.actTime
  activationTime_pos := w.parameters.actTime_pos
  activationTime_le := w.parameters.actTime_le
  kappa := w.parameters.kappa
  kappa_pos := w.parameters.kappa_pos
  kappa_le_one := w.parameters.kappa_lt_one.le
  axialWidth := w.parameters.widthU
  axialWidth_pos := w.parameters.widthU_pos
  angularWidth := w.parameters.widthA
  angularWidth_pos := w.parameters.widthA_pos
  before_big := w.parameters.before_big
  finish := w.parameters.finish_before.le
  shapeTime := T
  shapeTime_pos := hT

/-! ## Joining the heat completion of the same outgoing profile -/

theorem physical_band_in_parameterInterval {eta} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    eta ∈ ReferencePath.parameterInterval := by grind [ReferencePath.parameterInterval, NaturalAxisCoefficients.window]

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

noncomputable def heatJoin : ℝ := c.radius * matchFraction
noncomputable def heatBlend (X : ℝ) : ℝ := ShapeTransition.radialSwitch c.heatJoin 1 X
noncomputable def heatedE (coef : ℝ → HeatedOutgoing.Coeff) (p : Point) : ℝ :=
  c.E p + c.heatBlend p.1 * (HeatedOutgoing.E F c.radius coef p - c.E p)
noncomputable def heatedPi (coef : ℝ → HeatedOutgoing.Coeff) (p : Point) : ℝ :=
  F.axisDatum p.2 + moments c.U (c.heatedE coef) p.1 p.2 4
theorem heatJoin_pos : 0 < c.heatJoin := mul_pos c.radius_pos matchFraction_pos
theorem heatJoin_lt_radius : c.heatJoin < c.radius :=
  mul_lt_of_lt_one_right c.radius_pos matchFraction_lt_one
theorem heatBlend_smooth : ContDiff ℝ ∞ c.heatBlend :=
  ShapeTransition.radialSwitch_contDiff c.heatJoin_pos (by norm_num)

theorem heatBlend_before {X} (hX : X ≤ c.heatJoin) : c.heatBlend X = 0 :=
  ShapeTransition.radialSwitch_zero c.heatJoin_pos (by norm_num) hX

theorem heatBlend_after {X} (hX : c.radius ≤ X) : c.heatBlend X = 1 := by
  have hXp := c.radius_pos.trans_le hX
  have hA : c.radius / c.heatJoin = 1 / exp (-5) := by
    unfold heatJoin matchFraction
    rw [div_mul_eq_div_div, div_self c.radius_pos.ne']
  have hB : (5 : ℝ) ≤ log (X / c.heatJoin) := by
    have h := log_le_log (div_pos c.radius_pos c.heatJoin_pos)
      ((div_le_div_iff_of_pos_right c.heatJoin_pos).2 hX)
    rw [hA, log_div one_ne_zero (exp_pos _).ne', log_one, log_exp] at h
    norm_num at h
    exact h
  unfold heatBlend
  rw [ShapeTransition.radialSwitch_eq c.heatJoin_pos (by norm_num : (0 : ℝ) < 1) hXp, div_one]
  exact OutgoingSchedule.sigma_one (by linarith)

theorem heatedE_before coef {p} (hp : p.1 ≤ c.heatJoin) :
    c.heatedE coef p = c.E p := by simp [heatedE, c.heatBlend_before hp, zero_mul, add_zero]

theorem heatedE_after coef {p}
    (hp : c.heatJoin < p.1) : c.heatedE coef p = HeatedOutgoing.E F c.radius coef p := by
  by_cases hR : p.1 ≤ c.radius
  · have hX := c.heatJoin_pos.trans hp
    have hE := (c.physical_after_match hp).2
    have hH := HeatedOutgoing.E_before_patch F c.radius coef p.2 p.1 c.radius_pos hX
      (hR.trans (HeatedOutgoing.entrance_before_patch F c.radius c.radius_pos).le)
    change c.E p + c.heatBlend p.1 * (HeatedOutgoing.E F c.radius coef p - c.E p) = _
    rw [show HeatedOutgoing.E F c.radius coef p = OutgoingDilation.E F c.radius p from hH, hE]
    ring
  · simp only [heatedE, c.heatBlend_after (le_of_not_ge hR), one_mul]
    ring

theorem heated_fields_after coef {p}
    (hp : c.heatJoin < p.1) :
    c.U p = HeatedOutgoing.U F c.radius p ∧ c.heatedE coef p = HeatedOutgoing.E F c.radius coef p :=
  ⟨(c.physical_after_match hp).1, c.heatedE_after coef hp⟩

end Controls

theorem density_dilate_integrable R (hR : 0 < R) U E r eta
    i (hf : IntegrableOn
      (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x i) (Ioc 0 (r / R))) :
    IntegrableOn (fun x => density (fun t => dilateField R U (t, eta))
      (fun t => dilateField R E (t, eta)) x i) (Ioc 0 r) := by
  have hi := (OutgoingDilation.integrable_dilate_Ioc _ R r hR hf).const_mul (dilationFactor R i / R)
  apply IntegrableOn.congr_fun hi _ measurableSet_Ioc
  intro x hx
  have he := density_dilate R hR U E eta (div_pos hx.1 hR) i
  rw [mul_div_cancel₀ _ hR.ne'] at he
  calc
    _ = (dilationFactor R i * density (fun t => U (t, eta)) (fun t => E (t, eta)) (x / R) i) / R := by ring
    _ = _ := (div_eq_iff hR.ne').2 (by simpa [mul_comm] using he.symm)

theorem heated_outgoing_density_integrable {F} {R B}
    (w : HeatedOutgoing.CompensationWitness F R B) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) r i :
    IntegrableOn (fun x => density (fun t => HeatedOutgoing.U F R (t, eta))
      (fun t => HeatedOutgoing.E F R w.coefficients (t, eta)) x i) (Ioc 0 r) := by
  fin_cases i
  · exact (w.mass_integrable eta).mono_set (fun _ hx => hx.1)
  · have hb := density_dilate_integrable R w.radius_pos F.U F.E r eta 1
      (outgoing_density_integrable F eta (r / R) 1)
    apply IntegrableOn.congr_fun
      (hb.add ((w.changeRow_integrable eta 2 hη).mono_set (fun _ hx => hx.1))) _ measurableSet_Ioc
    intro x _
    change sqrt (2 * x) * OutgoingDilation.E F R (x, eta) +
        sqrt (2 * x) * (HeatedOutgoing.E F R w.coefficients (x, eta) - OutgoingDilation.E F R (x, eta)) =
      sqrt (2 * x) * HeatedOutgoing.E F R w.coefficients (x, eta)
    ring
  · apply IntegrableOn.congr_fun ((w.angular_integrable eta).mono_set (fun _ hx => hx.1))
      _ measurableSet_Ioc
    intro x _
    change (sqrt (2 * x) * HeatedOutgoing.E F R w.coefficients (x, eta)) *
        HeatedOutgoing.U F R (x, eta) =
      HeatedOutgoing.U F R (x, eta) * sqrt (2 * x) * HeatedOutgoing.E F R w.coefficients (x, eta)
    ring
  · exact (w.energy_integrable eta hη).mono_set (fun _ hx => hx.1)
  · apply IntegrableOn.congr_fun
      (((w.canonicalKernel_integrable eta hη).mono_set (fun _ hx => hx.1)).div_const 2)
      _ measurableSet_Ioc
    intro x _
    change (HeatedOutgoing.E F R w.coefficients (x, eta) ^ 2 / x) / 2 =
      HeatedOutgoing.E F R w.coefficients (x, eta) ^ 2 / (2 * x)
    rw [div_div, mul_comm x 2]

theorem prefix_integrable_replace {f g : ℝ → ℝ} {a r} (ha : 0 ≤ a) (har : a ≤ r)
    (hf : IntegrableOn f (Ioc 0 a)) (hg : IntegrableOn g (Ioc 0 r))
    (tail : ∀ x, a < x → f x = g x) : IntegrableOn f (Ioc 0 r) := by
  have ht : IntegrableOn f (Ioc a r) := by
    apply IntegrableOn.congr_fun (hg.mono_set (fun _ hx => ⟨ha.trans_lt hx.1, hx.2⟩))
      _ measurableSet_Ioc
    exact fun x hx => (tail x hx.1).symm
  rw [← Ioc_union_Ioc_eq_Ioc ha har]
  exact hf.union ht

theorem global_integral_replace_renormalized {f g b : ℝ → ℝ} {a} (ha : 0 ≤ a)
    (hf : IntegrableOn f (Ioc 0 a)) (hg : IntegrableOn g (Ioc 0 a))
    (hgb : IntegrableOn (fun x => g x - b x) (Ioi 0))
    (head : (∫ x in Ioc 0 a, f x) = ∫ x in Ioc 0 a, g x)
    (tail : ∀ x, a < x → f x = g x) :
    IntegrableOn (fun x => f x - b x) (Ioi 0) ∧
      (∫ x in Ioi 0, f x - b x) = ∫ x in Ioi 0, g x - b x := by
  have hb : IntegrableOn b (Ioc 0 a) := by
    apply IntegrableOn.congr_fun (hg.sub (hgb.mono_set (fun _ hx => hx.1))) _ measurableSet_Ioc
    intro x _
    change g x - (g x - b x) = b x
    ring
  apply global_integral_replace ha (hf.sub hb) hgb
  · simp [integral_sub hf hb, integral_sub hg hb, head, integral_sub]
  · aesop

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

theorem heated_moments_at_match {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    moments c.U (c.heatedE w.coefficients) c.heatJoin eta =
      moments (HeatedOutgoing.U F c.radius) (HeatedOutgoing.E F c.radius w.coefficients) c.heatJoin eta := by
  rw [(show moments c.U (c.heatedE w.coefficients) c.heatJoin eta = moments c.U c.E c.heatJoin eta by
      ext i
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      simp [density, c.heatedE_before w.coefficients (p := (x, eta)) hx.2]), c.physical_moments hsep (X := c.heatJoin) le_rfl (physical_band_in_parameterInterval hη) hs]
  ext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hE := HeatedOutgoing.E_before_patch F c.radius w.coefficients eta x c.radius_pos hx.1
    (hx.2.trans (c.heatJoin_lt_radius.le.trans (HeatedOutgoing.entrance_before_patch F c.radius c.radius_pos).le))
  simp [density, hE, HeatedOutgoing.U]

theorem heated_density_integrable_at_match {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) i :
    IntegrableOn (fun x => density (fun t => c.U (t, eta))
      (fun t => c.heatedE w.coefficients (t, eta)) x i) (Ioc 0 c.heatJoin) := by
  apply IntegrableOn.congr_fun
    (c.physical_density_integrable hsep c.heatJoin_pos.le (physical_band_in_parameterInterval hη) hs i)
    _ measurableSet_Ioc
  intro x hx
  simp [density, c.heatedE_before w.coefficients (p := (x, eta)) hx.2]

theorem heated_density_integrable {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {eta r}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta)
    (hr : c.heatJoin ≤ r) i :
    IntegrableOn (fun x => density (fun t => c.U (t, eta))
      (fun t => c.heatedE w.coefficients (t, eta)) x i) (Ioc 0 r) := by
  apply prefix_integrable_replace c.heatJoin_pos.le hr
    (c.heated_density_integrable_at_match w hsep hη hs i)
    (heated_outgoing_density_integrable w hη r i)
  intro x hx
  rcases c.heated_fields_after w.coefficients (p := (x, eta)) hx with ⟨hU, hE⟩
  simp [density, hU, hE]

theorem heated_moments {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {eta r}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) (hr : c.heatJoin ≤ r) :
    moments c.U (c.heatedE w.coefficients) r eta =
      moments (HeatedOutgoing.U F c.radius) (HeatedOutgoing.E F c.radius w.coefficients) r eta :=
  moments_propagate hr (c.heated_density_integrable w hsep hη hs hr)
    (heated_outgoing_density_integrable w hη r) (c.heated_moments_at_match w hsep hη hs)
    (fun _ hx => c.heated_fields_after w.coefficients hx)

theorem heated_row_transfer {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta)
    i (background : ℝ → ℝ)
    (hg : IntegrableOn (fun x => density (fun t => HeatedOutgoing.U F c.radius (t, eta))
      (fun t => HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x i - background x) (Ioi 0)) :
    IntegrableOn (fun x => density (fun t => c.U (t, eta))
      (fun t => c.heatedE w.coefficients (t, eta)) x i - background x) (Ioi 0) ∧
    (∫ x in Ioi 0, density (fun t => c.U (t, eta))
      (fun t => c.heatedE w.coefficients (t, eta)) x i - background x) =
    ∫ x in Ioi 0, density (fun t => HeatedOutgoing.U F c.radius (t, eta))
      (fun t => HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x i - background x := by
  apply global_integral_replace_renormalized c.heatJoin_pos.le
    (c.heated_density_integrable_at_match w hsep hη hs i)
    (heated_outgoing_density_integrable w hη c.heatJoin i) hg
    (congrArg (fun q => q i) (c.heated_moments_at_match w hsep hη hs))
  intro x hx
  rcases c.heated_fields_after w.coefficients (p := (x, eta)) hx with ⟨hU, hE⟩
  simp [density, hU, hE]

end Controls

theorem heated_outgoing_halfKernel_integrable {F} {R B}
    (w : HeatedOutgoing.CompensationWitness F R B) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    IntegrableOn (halfKernel (HeatedOutgoing.E F R w.coefficients) eta) (Ioi 0) := by
  rw [(funext (halfKernel_eq (HeatedOutgoing.E F R w.coefficients) eta) : halfKernel (HeatedOutgoing.E F R w.coefficients) eta = fun x => HeatedOutgoing.canonicalKernel F R w.coefficients eta x / 2)]
  exact (w.canonicalKernel_integrable eta hη).div_const 2

theorem heated_outgoing_axis_halfKernel {F} {R B}
    (w : HeatedOutgoing.CompensationWitness F R B) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    F.axisDatum eta = -(∫ x in Ioi 0, halfKernel (HeatedOutgoing.E F R w.coefficients) eta x) := by
  rw [(funext (halfKernel_eq (HeatedOutgoing.E F R w.coefficients) eta) : halfKernel (HeatedOutgoing.E F R w.coefficients) eta = fun x => HeatedOutgoing.canonicalKernel F R w.coefficients eta x / 2), integral_div]
  have ha := w.axisDatum_eq eta hη
  dsimp [HeatedOutgoing.axisDatum] at ha
  linarith

theorem heated_outgoing_pressure_prefix {F} {R B}
    (w : HeatedOutgoing.CompensationWitness F R B) {eta X}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hX : 0 ≤ X) :
    F.axisDatum eta + moments (HeatedOutgoing.U F R) (HeatedOutgoing.E F R w.coefficients) X eta 4 =
      HeatedOutgoing.Pi F R w.coefficients (X, eta) := by
  rw [heated_outgoing_axis_halfKernel w hη]
  change -(∫ x in Ioi 0, halfKernel _ eta x) + (∫ x in Ioc 0 X, halfKernel _ eta x) = _
  rw [canonical_past_identity (heated_outgoing_halfKernel_integrable w hη) hX]
  simp_rw [halfKernel_eq]
  rw [integral_div]
  unfold HeatedOutgoing.Pi HeatedOutgoing.canonicalKernel
  ring

/-- The five global conditions are stated for the literal final fields. -/
structure FiveMomentCertificate (U E : Field) (powerH : ℝ → ℝ) (P0 eta : ℝ) : Prop where
  mass_integrable : IntegrableOn (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x 0) (Ioi 0)
  transport_integrable : IntegrableOn (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x 2) (Ioi 0)
  energy_integrable : IntegrableOn (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x 3) (Ioi 0)
  angular_integrable : IntegrableOn (fun x => density (fun t => U (t, eta)) (fun t => E (t, eta)) x 1 - powerH x) (Ioi 0)
  pressure_integrable : IntegrableOn (halfKernel E eta) (Ioi 0)
  mass_zero : (∫ x in Ioi 0, U (x, eta)) = 0
  transport_zero : (∫ x in Ioi 0, U (x, eta) * sqrt (2 * x) * E (x, eta)) = 0
  energy_zero : (∫ x in Ioi 0, U (x, eta) ^ 2 - E (x, eta) ^ 2 / 2) = 0
  angular_zero : (∫ x in Ioi 0, sqrt (2 * x) * E (x, eta) - powerH x) = 0
  pressure_datum : P0 = -(∫ x in Ioi 0, halfKernel E eta x)

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

theorem heated_pressure_data {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    IntegrableOn (halfKernel (c.heatedE w.coefficients) eta) (Ioi 0) ∧
      F.axisDatum eta = -(∫ x in Ioi 0, halfKernel (c.heatedE w.coefficients) eta x) := by
  have h := c.heated_row_transfer w hsep hη hs 4 (fun _ => 0) (show IntegrableOn (fun x => density (fun t => HeatedOutgoing.U F c.radius (t, eta))
      (fun t => HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 4 - 0) (Ioi 0) by
      simp [sub_zero]
      exact heated_outgoing_halfKernel_integrable w hη)
  simp [sub_zero] at h
  exact ⟨h.1, (heated_outgoing_axis_halfKernel w hη).trans (congrArg Neg.neg h.2).symm⟩

theorem heated_five_moments {B D} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hF : Specification F D) (hsep : c.separation ≤ exp (-8)) {eta}
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    FiveMomentCertificate c.U (c.heatedE w.coefficients) (OutgoingDilation.powerH F c.radius)
      (F.axisDatum eta) eta := by
  have h0 := c.heated_row_transfer w hsep hη hs 0 (fun _ => 0) (show IntegrableOn (fun x => density (fun t => HeatedOutgoing.U F c.radius (t, eta))
      (fun t => HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 0 - 0) (Ioi 0) by
      simp only [sub_zero]
      exact w.mass_integrable eta)
  have h2 := c.heated_row_transfer w hsep hη hs 2 (fun _ => 0) (show IntegrableOn (fun x => density (fun t => HeatedOutgoing.U F c.radius (t, eta))
      (fun t => HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 2 - 0) (Ioi 0) by
      convert! w.angular_integrable eta using 1
      funext x
      change HeatedOutgoing.U F c.radius (x, eta) * sqrt (2 * x) *
          HeatedOutgoing.E F c.radius w.coefficients (x, eta) - 0 = _
      unfold HeatedOutgoing.H
      ring)
  have h3 := c.heated_row_transfer w hsep hη hs 3 (fun _ => 0) (show IntegrableOn (fun x => density (fun t => HeatedOutgoing.U F c.radius (t, eta))
      (fun t => HeatedOutgoing.E F c.radius w.coefficients (t, eta)) x 3 - 0) (Ioi 0) by
      simp only [sub_zero]
      exact w.energy_integrable eta hη)
  have h1 := c.heated_row_transfer w hsep hη hs 1 (OutgoingDilation.powerH F c.radius)
    (w.renormalized_integrable eta hη)
  have h4 := c.heated_pressure_data w hsep hη hs
  simp only [sub_zero] at h0 h2 h3
  refine ⟨h0.1, h2.1, h3.1, h1.1, h4.1, h0.2.trans (w.mass_zero eta), ?_,
    h3.2.trans (w.energy_zero hF eta hη), h1.2.trans (w.renormalized_zero eta hη), h4.2⟩
  refine h2.2.trans ?_
  convert! w.angular_zero eta using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  change HeatedOutgoing.U F c.radius (x, eta) * sqrt (2 * x) *
      HeatedOutgoing.E F c.radius w.coefficients (x, eta) = _
  unfold HeatedOutgoing.H
  ring

theorem heated_pressure_canonical {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {X eta} (hX : 0 ≤ X)
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    c.heatedPi w.coefficients (X, eta) =
      -(1 / 2 : ℝ) * ∫ x in Ioi X, c.heatedE w.coefficients (x, eta) ^ 2 / x := by
  have hp := c.heated_pressure_data w hsep hη hs
  change F.axisDatum eta + (∫ x in Ioc 0 X, halfKernel (c.heatedE w.coefficients) eta x) = _
  rw [hp.2, canonical_past_identity hp.1 hX]
  simp_rw [halfKernel_eq]
  rw [integral_div]
  ring

theorem heated_pressure_after {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {X eta} (hX : c.heatJoin ≤ X)
    (hη : eta ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt eta) :
    c.heatedPi w.coefficients (X, eta) = HeatedOutgoing.Pi F c.radius w.coefficients (X, eta) := by
  change F.axisDatum eta + moments c.U (c.heatedE w.coefficients) X eta 4 = _
  rw [c.heated_moments w hsep hη hs hX]
  exact heated_outgoing_pressure_prefix w hη (c.heatJoin_pos.le.trans hX)

end Controls

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

noncomputable def seedProfiles : ProfileHistories.Profiles A.referenceInput.radialDomain :=
  TransitionRamp.physicalProfiles A.natural.profile.family A.scale_pos A.small
    c.referenceWidth_pos c.referenceWidth_small F.axisDatum_contDiff (κ := c.kappa)
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos

theorem Xi_lt_heatJoin (hsep : c.separation ≤ exp (-8)) : Xi < c.heatJoin := (c.shape_clock_after_Xi hsep).trans_lt
    (mul_lt_mul_of_pos_left (exp_lt_exp.2 (by norm_num : (-8 : ℝ) < -5)) c.radius_pos)

theorem activation_collar_le_Xi : (4 / A.scale) * exp c.referenceWidth ≤ Xi := by
  have h := mul_le_mul_of_nonneg_left (exp_le_exp.2 c.before_big) c.reference.radius0_pos.le
  change c.reference.radius0 * exp c.referenceWidth ≤ Xi
  exact (h.trans_eq (show c.reference.radius0 * exp c.reference.bigTime = 100 by
      rw [TransitionRamp.StockReference.bigTime,
        exp_log (div_pos (by norm_num) c.reference.radius0_pos),
        mul_div_cancel₀ _ c.reference.radius0_pos.ne'])).trans (by norm_num [Xi])

theorem heatedE_positive {B} (w : HeatedOutgoing.CompensationWitness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {p}
    (hX : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) (hs : SmallDebt F c.debt p.2) :
    0 < c.heatedE w.coefficients p := by
  by_cases hp : p.1 ≤ c.heatJoin
  · rw [c.heatedE_before w.coefficients hp]
    exact c.E_positive hsep hX (physical_band_in_parameterInterval hη) hs
  · rw [c.heatedE_after w.coefficients (lt_of_not_ge hp)]
    exact w.positive p.2 p.1 hη hX

end Controls

/-! ## One ordinary smooth extension of the same physical nominal profile -/

namespace Controls
open scoped Topology ContDiff BigOperators

variable {F : Profile} {A : AxisStage F} (c : Controls A)

noncomputable def extendedE (coef : ℝ → ExtendedHeatedOutgoing.Coeff) (p : Point) : ℝ :=
  c.E p + c.heatBlend p.1 * (ExtendedHeatedOutgoing.E F c.radius coef p - c.E p)
noncomputable def extendedf (coef : ℝ → ExtendedHeatedOutgoing.Coeff) (p : Point) : ℝ :=
  if p.1 ≤ Xi then c.f p else c.extendedE coef p / sqrt (2 * p.1)
noncomputable def extendedPi (coef : ℝ → ExtendedHeatedOutgoing.Coeff) (p : Point) : ℝ :=
  F.axisDatum p.2 + ProfileHistories.primitive (c.extendedf coef · ^ 2) p

noncomputable def extendedDomain : ProfileHistories.RadialDomain where
  carrier := {p | p ∈ c.admissibleDomain.carrier ∧ p.2 ∈ ExtendedHeatedOutgoing.parameterDomain}
  isOpen := c.admissibleDomain.isOpen.inter (ExtendedHeatedOutgoing.parameterDomain_open.preimage continuous_snd)
  scale_mem := by
    intro p hp t ht
    exact ⟨c.admissibleDomain.scale_mem p hp.1 t ht, hp.2⟩

theorem extendedDomain_nonnegative {p : Point} (hX : 0 ≤ p.1)
    (hη : p.2 ∈ ReferencePath.parameterInterval) (he : p.2 ∈ ExtendedHeatedOutgoing.parameterDomain)
    (hs : SmallDebt F c.debt p.2) : p ∈ c.extendedDomain.carrier :=
  ⟨c.admissible_nonnegative hX hη hs, he⟩

theorem extendedE_before coef {p}
    (hp : p.1 ≤ c.heatJoin) : c.extendedE coef p = c.E p := by
  simp [extendedE, c.heatBlend_before hp, zero_mul, add_zero]

theorem extendedE_eq_sqrt_f coef
    (hsep : c.separation ≤ exp (-8)) {p} (hX : 0 < p.1) :
    c.extendedE coef p = sqrt (2 * p.1) * c.extendedf coef p := by
  by_cases hp : p.1 ≤ Xi
  · rw [extendedf, ite_eq_left hp, c.extendedE_before coef (hp.trans (c.Xi_lt_heatJoin hsep).le)]
    exact c.E_eq_sqrt_mul_f hsep hX
  · rw [extendedf, ite_eq_right hp, mul_div_cancel₀ _
      (sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne']

theorem extendedE_smoothAt {B} (w : ExtendedHeatedOutgoing.Witness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {p : Point} (hX : 0 < p.1)
    (hp : p ∈ c.extendedDomain.carrier) : ContDiffAt ℝ ∞ (c.extendedE w.coefficients) p := by
  have hc := c.E_smoothAt hsep hX hp.1.1.2 hp.1.2
  exact hc.add (((c.heatBlend_smooth.comp contDiff_fst).contDiffAt).mul
    ((w.fields_contDiffAt ⟨hX, hp.2⟩).1.sub hc))

theorem extendedf_smoothAt {B} (w : ExtendedHeatedOutgoing.Witness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) {p : Point} (hp : p ∈ c.extendedDomain.carrier) :
    ContDiffAt ℝ ∞ (c.extendedf w.coefficients) p := by
  by_cases hX : 0 < p.1
  · have hA : ContDiffAt ℝ ∞ (fun q => sqrt (2 * q.1)) p :=
      (contDiffAt_const.mul contDiffAt_fst).sqrt (show 2 * p.1 ≠ 0 by positivity)
    apply ((c.extendedE_smoothAt w hsep hX hp).div hA
      (sqrt_pos.2 (show 0 < 2 * p.1 by positivity)).ne').congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX)] with q hq
    apply (eq_div_iff (sqrt_pos.2 (show 0 < 2 * q.1 by positivity)).ne').2
    simpa [mul_comm] using (c.extendedE_eq_sqrt_f w.coefficients hsep hq).symm
  · have hb : p.1 < Xi := (le_of_not_gt hX).trans_lt Xi_pos
    apply (c.f_smoothAt hsep hp.1.1 hp.1.2).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hb)] with q hq
    exact ite_eq_left hq.le

noncomputable def extendedProfiles {B : ℝ} (w : ExtendedHeatedOutgoing.Witness F c.radius B)
    (hsep : c.separation ≤ exp (-8)) : ProfileHistories.Profiles c.extendedDomain where
  f := c.extendedf w.coefficients
  U := c.U
  f_smooth := fun _ hp => (c.extendedf_smoothAt w hsep hp).contDiffWithinAt
  U_smooth := fun _ hp => (c.U_smoothAt hsep hp.1.1 hp.1.2).contDiffWithinAt
  pressure0 := F.axisDatum
  pressure0_smooth := fun _ _ => F.axisDatum_contDiff.contDiffAt

theorem extendedE_physical coef {p}
    (hX : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    c.extendedE coef p = c.heatedE coef p := by
  unfold extendedE heatedE
  rw [show ExtendedHeatedOutgoing.E F c.radius coef p = HeatedOutgoing.E F c.radius coef p from
    ExtendedHeatedOutgoing.E_eq_physical F c.radius coef p.2 p.1 hη hX]

theorem extendedPi_physical coef
    (hsep : c.separation ≤ exp (-8)) {p}
    (hX : 0 ≤ p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    c.extendedPi coef p = c.heatedPi coef p := by
  unfold extendedPi heatedPi
  congr 1
  rw [ProfileHistories.primitive, intervalIntegral.integral_of_le hX]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change c.extendedf coef (x, p.2) ^ 2 = c.heatedE coef (x, p.2) ^ 2 / (2 * x)
  rw [← c.extendedE_physical coef (p := (x, p.2)) hx.1 hη,
    c.extendedE_eq_sqrt_f coef hsep hx.1, mul_pow,
    sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx.1.le),
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hx.1.ne')]

theorem extended_seed_fields coef
    (hsep : c.separation ≤ exp (-8)) {p} (hp : p.1 ≤ Xi) :
    c.extendedf coef p = c.seedProfiles.f p ∧ c.U p = c.seedProfiles.U p := by
  rw [extendedf, ite_eq_left hp, c.f_before_Xi hp]
  exact ⟨rfl, (c.physical_before_Xi hsep hp).1⟩

theorem extended_seed_pressure coef
    (hsep : c.separation ≤ exp (-8)) {p} (hX : 0 ≤ p.1) (hp : p.1 ≤ Xi) :
    c.extendedPi coef p = c.seedProfiles.pressure p := by
  unfold extendedPi
  change F.axisDatum p.2 + ProfileHistories.primitive (c.extendedf coef · ^ 2) p =
    F.axisDatum p.2 + ProfileHistories.primitive (c.seedProfiles.f · ^ 2) p
  congr 1
  rw [ProfileHistories.primitive, ProfileHistories.primitive,
    intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change c.extendedf coef (x, p.2) ^ 2 = c.seedProfiles.f (x, p.2) ^ 2
  rw [(c.extended_seed_fields coef hsep (p := (x, p.2)) (hx.2.trans hp)).1]

end Controls

theorem FiveMomentCertificate.congr {U E V G} {powerH} {P0 eta}
    (h : FiveMomentCertificate U E powerH P0 eta)
    (he : ∀ x, 0 < x → V (x, eta) = U (x, eta) ∧ G (x, eta) = E (x, eta)) :
    FiveMomentCertificate V G powerH P0 eta := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply IntegrableOn.congr_fun h.mass_integrable _ measurableSet_Ioi
    intro x hx
    simp [density, (he x hx).1, (he x hx).2]
  · apply IntegrableOn.congr_fun h.transport_integrable _ measurableSet_Ioi
    intro x hx
    simp [density, (he x hx).1, (he x hx).2]
  · apply IntegrableOn.congr_fun h.energy_integrable _ measurableSet_Ioi
    intro x hx
    simp [density, (he x hx).1, (he x hx).2]
  · apply IntegrableOn.congr_fun h.angular_integrable _ measurableSet_Ioi
    intro x hx
    simp [density, (he x hx).1, (he x hx).2]
  · apply IntegrableOn.congr_fun h.pressure_integrable _ measurableSet_Ioi
    intro x hx
    simp [halfKernel, (he x hx).2]
  · calc
      (∫ x in Ioi 0, V (x, eta)) = ∫ x in Ioi 0, U (x, eta) :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => (he x hx).1)
      _ = 0 := h.mass_zero
  · calc
      (∫ x in Ioi 0, V (x, eta) * sqrt (2 * x) * G (x, eta)) =
          ∫ x in Ioi 0, U (x, eta) * sqrt (2 * x) * E (x, eta) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [(he x hx).1, (he x hx).2]
      _ = 0 := h.transport_zero
  · calc
      (∫ x in Ioi 0, V (x, eta) ^ 2 - G (x, eta) ^ 2 / 2) =
          ∫ x in Ioi 0, U (x, eta) ^ 2 - E (x, eta) ^ 2 / 2 := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [(he x hx).1, (he x hx).2]
      _ = 0 := h.energy_zero
  · calc
      (∫ x in Ioi 0, sqrt (2 * x) * G (x, eta) - powerH x) =
          ∫ x in Ioi 0, sqrt (2 * x) * E (x, eta) - powerH x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [(he x hx).2]
      _ = 0 := h.angular_zero
  · rw [h.pressure_datum]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [halfKernel, (he x hx).2]

/-- One common nominal profile. All functions below are computed from these
retained witnesses; the debt condition is the explicit normalized IFT test. -/
structure Witness (F : Profile) where
  axis : AxisStage F
  controls : Controls axis
  outgoingBound : ℝ
  outgoing_specification : Specification F outgoingBound
  heatBound : ℝ
  heat : ExtendedHeatedOutgoing.Witness F controls.radius heatBound
  separated : controls.separation ≤ exp (-8)
  debt_small : ∀ eta ∈ HeatedOutgoing.parameterDomain, SmallDebt F controls.debt eta

namespace Witness
open scoped Topology ContDiff BigOperators

variable {F : Profile} (W : Witness F)

noncomputable def f : Field := W.controls.extendedf W.heat.coefficients
noncomputable def U : Field := W.controls.U
noncomputable def E : Field := W.controls.extendedE W.heat.coefficients
noncomputable def H (p : Point) : ℝ := sqrt (2 * p.1) * W.E p
noncomputable def Pi : Field := W.controls.extendedPi W.heat.coefficients
noncomputable def domain : ProfileHistories.RadialDomain := W.controls.extendedDomain
noncomputable def profiles : ProfileHistories.Profiles W.domain :=
  W.controls.extendedProfiles W.heat W.separated

theorem domain_contains {p : Point} (hX : 0 ≤ p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    p ∈ W.domain.carrier := W.controls.extendedDomain_nonnegative hX
  (physical_band_in_parameterInterval hη) (ExtendedHeatedOutgoing.physicalBand_subset hη)
    (W.debt_small p.2 hη)

/-- Compactness of the physical band gives one common open parameter interval
for all nonnegative radii, with the same fields and repair coefficients. -/
theorem exists_parameter_interval :
    ∃ a, 1 < a ∧ a < 3 / 2 ∧ ∀ X, 0 ≤ X →
      ∀ eta ∈ Ioo (-a) a, (X, eta) ∈ W.domain.carrier := by
  let V : Set ℝ := {eta | (0, eta) ∈ W.domain.carrier}
  obtain ⟨a, ha, ha', hV⟩ := ExtendedHeatedOutgoing.exists_symmetric_neighborhood (W.domain.isOpen.preimage (continuous_const.prodMk continuous_id) : IsOpen V) (fun _ hη => W.domain_contains le_rfl hη : HeatedOutgoing.parameterDomain ⊆ V)
  refine ⟨a, ha, ha', ?_⟩
  intro X hX eta hη
  have hp := hV hη
  exact W.controls.extendedDomain_nonnegative hX hp.1.1.2 hp.2 hp.1.2

theorem E_eq_sqrt_f {p} (hX : 0 < p.1) : W.E p = sqrt (2 * p.1) * W.f p :=
  W.controls.extendedE_eq_sqrt_f W.heat.coefficients W.separated hX

theorem E_positive {p} (hX : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    0 < W.E p := by
  change 0 < W.controls.extendedE W.heat.coefficients p
  rw [W.controls.extendedE_physical W.heat.coefficients hX hη]
  exact W.controls.heatedE_positive W.heat.physical W.separated hX hη (W.debt_small p.2 hη)

theorem five_moments {eta} (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    FiveMomentCertificate W.U W.E (OutgoingDilation.powerH F W.controls.radius) (F.axisDatum eta) eta := by
  apply (W.controls.heated_five_moments W.heat.physical W.outgoing_specification W.separated hη
    (W.debt_small eta hη)).congr
  intro x hx
  exact ⟨rfl, W.controls.extendedE_physical W.heat.coefficients hx hη⟩

theorem pressure_canonical {X eta} (hX : 0 ≤ X) (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    W.Pi (X, eta) = -(1 / 2 : ℝ) * ∫ x in Ioi X, W.E (x, eta) ^ 2 / x := by
  change W.controls.extendedPi W.heat.coefficients (X, eta) = _
  rw [W.controls.extendedPi_physical W.heat.coefficients W.separated hX hη]
  have hc := W.controls.heated_pressure_canonical W.heat.physical W.separated hX hη (W.debt_small eta hη)
  rw [show W.heat.physical.coefficients = W.heat.coefficients from rfl] at hc
  rw [hc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change W.controls.heatedE W.heat.coefficients (x, eta) ^ 2 / x = W.E (x, eta) ^ 2 / x
  rw [show W.E (x, eta) = W.controls.heatedE W.heat.coefficients (x, eta) from
    W.controls.extendedE_physical W.heat.coefficients (hX.trans_lt hx) hη]

theorem seed_agreement {p} (hX : 0 ≤ p.1) (hp : p.1 ≤ Xi) :
    W.f p = W.controls.seedProfiles.f p ∧ W.U p = W.controls.seedProfiles.U p ∧
      W.Pi p = W.controls.seedProfiles.pressure p :=
  ⟨(W.controls.extended_seed_fields W.heat.coefficients W.separated hp).1,
    (W.controls.extended_seed_fields W.heat.coefficients W.separated hp).2,
    W.controls.extended_seed_pressure W.heat.coefficients W.separated hX hp⟩

theorem heat_agreement {p} (hX : W.controls.heatJoin < p.1)
    (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    W.U p = HeatedOutgoing.U F W.controls.radius p ∧
    W.E p = HeatedOutgoing.E F W.controls.radius W.heat.physical.coefficients p ∧
    W.Pi p = HeatedOutgoing.Pi F W.controls.radius W.heat.physical.coefficients p := by
  have hx := W.controls.heatJoin_pos.trans hX
  refine ⟨(W.controls.heated_fields_after W.heat.coefficients hX).1, ?_, ?_⟩
  · exact (W.controls.extendedE_physical W.heat.coefficients hx hη).trans
      (W.controls.heatedE_after W.heat.coefficients hX)
  · exact (W.controls.extendedPi_physical W.heat.coefficients W.separated hx.le hη).trans
      (W.controls.heated_pressure_after W.heat.physical W.separated hX.le hη (W.debt_small p.2 hη))

theorem moments_after {r eta} (hr : W.controls.heatJoin ≤ r)
    (hη : eta ∈ HeatedOutgoing.parameterDomain) :
    moments W.U W.E r eta =
      moments (HeatedOutgoing.U F W.controls.radius)
        (HeatedOutgoing.E F W.controls.radius W.heat.physical.coefficients) r eta := by
  rw [← W.controls.heated_moments W.heat.physical W.separated hη (W.debt_small eta hη) hr]
  ext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have he := W.controls.extendedE_physical W.heat.coefficients (p := (x, eta)) hx.1 hη
  simp [density, E, U, he, show W.heat.physical.coefficients = W.heat.coefficients from rfl]

/-- The axial field is unchanged after the matching patch, at every parameter. -/
theorem U_outgoing {p} (hp : W.controls.heatJoin < p.1) :
    W.U p = OutgoingDilation.U F W.controls.radius p :=
  (W.controls.physical_after_match hp).1

/-- The true mass history agrees on the ordinary open parameter domain. -/
theorem mass_outgoing {r eta} (hr : W.controls.heatJoin ≤ r)
    (hp : (r, eta) ∈ W.domain.carrier) :
    (∫ x in Ioc 0 r, W.U (x, eta)) = OutgoingDilation.M F W.controls.radius eta r :=
  W.controls.physical_mass_after W.separated hr hp.1.1.2 hp.1.2

theorem after_pulse_open {r eta} (hr : W.controls.heatJoin < r)
    (hp : (r, eta) ∈ W.domain.carrier)
    (hfar : OutgoingDilation.pulseEndRadius F W.controls.radius ≤ r) :
    W.U (r, eta) = 0 ∧ (∫ x in Ioc 0 r, W.U (x, eta)) = 0 := by grind [OutgoingDilation.after_pulse, W.controls.radius_pos, W.controls.heatJoin_pos, W.U_outgoing, W.mass_outgoing]

/-- Past the matching radius the extension is the same extended heat field;
this equality has no restriction to the closed physical parameter band. -/
theorem E_extended_after_radius {p} (hp : W.controls.radius ≤ p.1) :
    W.E p = ExtendedHeatedOutgoing.E F W.controls.radius W.heat.coefficients p := by
  change W.controls.E p + W.controls.heatBlend p.1 *
    (ExtendedHeatedOutgoing.E F W.controls.radius W.heat.coefficients p - W.controls.E p) = _
  rw [W.controls.heatBlend_after hp]
  ring

theorem E_outgoing_before_patch {X eta} (hR : W.controls.radius ≤ X)
    (hp : X ≤ OutgoingDilation.patchRadius F W.controls.radius) :
    W.E (X, eta) = OutgoingDilation.E F W.controls.radius (X, eta) := by
  rw [W.E_extended_after_radius hR]
  exact ExtendedHeatedOutgoing.E_before_patch F W.controls.radius W.heat.coefficients eta X
    W.controls.radius_pos (W.controls.radius_pos.trans_le hR) hp

theorem E_outgoing_between_patch_and_switch {X eta} (hR : W.controls.radius ≤ X)
    (hp : OutgoingDilation.patchRadius F W.controls.radius *
      OutgoingDilation.compensationPatch.right ≤ X)
    (hK : X ≤ OutgoingDilation.switchRadius F W.controls.radius) :
    W.E (X, eta) = OutgoingDilation.E F W.controls.radius (X, eta) := by
  rw [W.E_extended_after_radius hR]
  exact ExtendedHeatedOutgoing.E_between_patch_and_switch F W.controls.radius W.heat.coefficients eta X
    W.controls.radius_pos (W.controls.radius_pos.trans_le hR) hp hK

end Witness

/-- Retain the cutoff margin from the same analytic input construction;
later ACT existence uses this margin without rechoosing the axis data. -/
theorem prepare_axis_with_cutoff F (hP : 2 ≤ F.data.core.P) {j}
    (hj : NaturalAxisData.SmallParameters F.data.h j) :
    ∃ prep : AxisPreparation F j, ∀ eta ∈ Icc (-1 : ℝ) 1,
      |NaturalAxisData.Z F.data.h j F.axisDatum eta| ≤ prep.delta →
        99 / 100 < NaturalAxisData.chi F.data.h j prep.sigma eta := by
  have he := NaturalAxisCoefficients.ideal_prefix_analytic_inputs (NaturalAxisRange.ofSmall hj)
    (SchedulePressure.admissible F.data) hP
    (fun y hy => SchedulePressure.clockWeight_ideal F.data hy)
    (fun y hy => SchedulePressure.shapeExponent_ideal F.data hy)
  have hd : F.axisDatum = PressureDatum.pressure
      (SchedulePressure.clockWeight F.data) (SchedulePressure.shapeExponent F.data) :=
    F.axisDatum_eq.trans (SchedulePressure.axisPressure_eq F.data)
  rw [← hd] at he
  obtain ⟨delta, sigma, hA, hB, hD, ⟨inputs⟩⟩ := he
  obtain ⟨bound, hC, entrances⟩ := NaturalEntrance.exists_entranceProfile inputs hj hB
    F.axisDatum_contDiff hA hD
  exact ⟨⟨delta, sigma, hA, hB, inputs, bound, hC, entrances⟩, hD⟩

end NavierStokes.NominalProfile
