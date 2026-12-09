module

public import NavierStokes.SlowBaseEndpoint
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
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
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.JointResidualLimits
public import NavierStokes.ModulatedExterior

@[expose] public section

/-!
# A radial gauge for the actual slow-base potential

Subtracting the swirl potential at the fixed physical coordinate `s = 1`
removes every radial integration constant, including those of the positive
slow orders.  The subtraction is a genuine curl-free axial field.  In the
heat exterior the resulting potential is a finite, anchored heat primitive,
which has a smooth extension through the terminal central plane.
-/

noncomputable section

namespace NavierStokes.TailGaugePotential

open Set Filter MeasureTheory ProblemStatement
open scoped Topology ContDiff


abbrev Point := AxisymmetricFields.ProfilePoint

/-- The radial anchor is physical and independent of the similarity scale. -/
noncomputable def radialAnchor (p : Point) : Point := (p.1, (1, p.2.2))

noncomputable def radialNormalize (K : Point → ℝ) (p : Point) : ℝ :=
  K p - K (radialAnchor p)

theorem radialAnchor_contDiff {n} : ContDiff ℝ n radialAnchor :=
  contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)

theorem radialNormalize_contDiffAt {K} {p} {n}
    (hK : ContDiffAt ℝ n K p) (hA : ContDiffAt ℝ n K (radialAnchor p)) :
    ContDiffAt ℝ n (radialNormalize K) p :=
  hK.sub (hA.comp p radialAnchor_contDiff.contDiffAt)

theorem radial_slice_hasDerivAt {K} {p : Point}
    (hK : DifferentiableAt ℝ K p) :
    HasDerivAt (fun s => K (p.1, (s, p.2.2))) (AxisymmetricFields.partialS K p) p.2.1 := by
  simpa [AxisymmetricFields.partialS, Function.comp_def, one_smul, id_eq] using
    hK.hasFDerivAt.comp_hasDerivAt p.2.1
      ((hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))

/-- This is the entire summed swirl potential, with all slow orders retained. -/
noncomputable def gaugedSwirl (a : ℕ → ℕ) (h C : ℝ) (d : SlowBorelBase.Coefficients) : Point → ℝ :=
  radialNormalize (SlowBorelBase.swirlPotential a h C d)

noncomputable def potential (a : ℕ → ℕ) (h C : ℝ) (d : SlowBorelBase.Coefficients) : VelocityField :=
  AxisymmetricFields.potential (SlowBorelBase.streamFactor a h C d) (gaugedSwirl a h C d)

theorem gaugedSwirl_smoothAt {a} (ha : StrictMono a) {h C}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d}
    (hd : SlowBorelBase.SmoothCoefficients d) {p} (ht : p.1 < 1) :
    ContDiffAt ℝ ∞ (gaugedSwirl a h C d) p :=
  radialNormalize_contDiffAt
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1 (SlowBorelBase.bundleComponent_smooth hd C 1) _ ht)
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1 (SlowBorelBase.bundleComponent_smooth hd C 1) _ ht)

theorem potential_smooth {a} (ha : StrictMono a) {h C}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d}
    (hd : SlowBorelBase.SmoothCoefficients d) :
    ContDiffOn ℝ ∞ (potential a h C d) (Iio 1 ×ˢ (univ : Set Space)) :=
  AxisymmetricFields.contDiffOn_potential
    (SlowBorelBase.physicalProfile_smoothOn ha hh hh1 (SlowBorelBase.bundleComponent_smooth hd C 0) _)
    (fun _ hp => (gaugedSwirl_smoothAt ha hh hh1 hd hp.1).contDiffWithinAt)

/-- Equality of the actual Euclidean curls, also on the spatial axis. -/
theorem spatialCurl_potential {a} (ha : StrictMono a) {h C}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d}
    (hd : SlowBorelBase.SmoothCoefficients d) {w} (ht : w.1 < 1) :
    SpatialCurl.spatialCurl (potential a h C d) w = SlowBorelBase.baseVelocity a h C d w := by
  have hH : DifferentiableAt ℝ (SlowBorelBase.streamFactor a h C d) (AxisymmetricFields.profilePoint w.1 w.2) :=
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1 (SlowBorelBase.bundleComponent_smooth hd C 0) _ ht).differentiableAt
      (by simp)
  have hK : DifferentiableAt ℝ (SlowBorelBase.swirlPotential a h C d) (AxisymmetricFields.profilePoint w.1 w.2) :=
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1 (SlowBorelBase.bundleComponent_smooth hd C 1) _ ht).differentiableAt
      (by simp)
  have hA : DifferentiableAt ℝ (SlowBorelBase.swirlPotential a h C d)
      (radialAnchor (AxisymmetricFields.profilePoint w.1 w.2)) :=
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1 (SlowBorelBase.bundleComponent_smooth hd C 1) _ ht).differentiableAt
      (by simp)
  have hN := (gaugedSwirl_smoothAt (C := C) ha hh hh1 hd
    (p := AxisymmetricFields.profilePoint w.1 w.2) ht).differentiableAt (by simp)
  have he : AxisymmetricFields.partialS (gaugedSwirl a h C d) (AxisymmetricFields.profilePoint w.1 w.2) =
      AxisymmetricFields.partialS (SlowBorelBase.swirlPotential a h C d) (AxisymmetricFields.profilePoint w.1 w.2) :=
    (fun {K : Point → ℝ} {p : Point}
      hK (hA : DifferentiableAt ℝ K (radialAnchor p)) ↦ show AxisymmetricFields.partialS (radialNormalize K) p = AxisymmetricFields.partialS K p by
        exact (radial_slice_hasDerivAt (hK.sub (hA.comp p ((radialAnchor_contDiff (n := 1)).differentiable (by norm_num)).differentiableAt) : DifferentiableAt ℝ (radialNormalize K) p)).unique
          ((radial_slice_hasDerivAt hK).sub_const (K (radialAnchor p)))) hK hA
  change AxisymmetricFields.velocity _ _ w = AxisymmetricFields.velocity _ _ w
  ext i
  fin_cases i
  · grind [AxisymmetricFields.velocity_zero _ _ _ _ hH hN, AxisymmetricFields.velocity_zero _ _ _ _ hH hK, AxisymmetricFields.velocity_zero]
  · grind [AxisymmetricFields.velocity_one _ _ _ _ hH hN, AxisymmetricFields.velocity_one _ _ _ _ hH hK, AxisymmetricFields.velocity_one]
  · simp [AxisymmetricFields.velocity_two _ _ _ _ hH hN, AxisymmetricFields.velocity_two _ _ _ _ hH hK, AxisymmetricFields.velocity_two]

/-! ## An actual smooth heat primitive through the terminal time -/

/-- The heat profile uses its proved smooth extension at negative time
remaining; on the past side this is exactly the original heat coefficient. -/
noncomputable def extendedHeatCoefficient (C h : ℝ) (p : Point) : ℝ :=
  C * (p.2.1 ^ RadialHeatProfile.spatialExponent (1 + h) *
    HeatProfileExtension.extension (1 + h) (2 * (1 - p.1) / p.2.1)) /
      Real.sqrt (2 * p.2.1)

theorem extendedHeatCoefficient_smoothAt C {h} (hh : 0 < h)
    {p} (hs : 0 < p.2.1) : ContDiffAt ℝ ∞ (extendedHeatCoefficient C h) p := (contDiffAt_const.mul
    ((contDiffAt_snd.fst.rpow_const_of_ne hs.ne').mul (((HeatProfileExtension.extension_contDiff (show 1 < 1 + h by linarith)).contDiffAt : ContDiffAt ℝ ∞ (HeatProfileExtension.extension (1 + h))
      (2 * (1 - p.1) / p.2.1)).comp p ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).div contDiffAt_snd.fst hs.ne' : ContDiffAt ℝ ∞ (fun q : Point => 2 * (1 - q.1) / q.2.1) p)))).div
      ((contDiffAt_const.mul contDiffAt_snd.fst).sqrt (by positivity))
      (ne_of_gt (Real.sqrt_pos.2 (by positivity)))

/-- Translating the radial variable by one makes the anchored integral a
standard radial history on a domain stable under contraction to zero. -/
noncomputable def shiftedRadialDomain : ProfileHistories.RadialDomain where
  carrier := {p | -1 < p.1}
  isOpen := isOpen_lt continuous_const continuous_fst
  scale_mem := by
    intro p hp v hv
    change -1 < v * p.1
    change -1 < p.1 at hp
    by_cases hpos : 0 ≤ p.1
    · exact lt_of_lt_of_le (by norm_num) (mul_nonneg hv.1 hpos)
    · have hneg : p.1 ≤ 0 := le_of_not_ge hpos
      have hle : p.1 ≤ v * p.1 := by nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (neg_nonneg.2 hneg)]
      exact hp.trans_le hle

noncomputable def shiftedHeat (C h : ℝ) (p : ℝ × ℝ) : ℝ :=
  extendedHeatCoefficient C h (p.2, (p.1 + 1, 0))

theorem shiftedHeat_smooth C {h} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (shiftedHeat C h) shiftedRadialDomain.carrier := by
  intro p hp
  have hs : 0 < p.1 + 1 := by change -1 < p.1 at hp; linarith
  exact ((extendedHeatCoefficient_smoothAt C hh (p := (p.2, (p.1 + 1, 0))) hs).comp p
    (contDiffAt_snd.prodMk ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_const))).contDiffWithinAt

/-- A finite heat primitive anchored at physical `s = 1`, for every time.
It equals `-∫ᵣ₌₁ˢ F(t,r)dr` and has no gauge divergence as `t → 1`. -/
noncomputable def heatPrimitive (C h : ℝ) (p : Point) : ℝ :=
  -ProfileHistories.primitive (shiftedHeat C h) (p.2.1 - 1, p.1)

theorem heatPrimitive_smoothAt C {h} (hh : 0 < h)
    {p} (hs : 0 < p.2.1) : ContDiffAt ℝ ∞ (heatPrimitive C h) p := by
  have hp : (p.2.1 - 1, p.1) ∈ shiftedRadialDomain.carrier := by
    change -1 < p.2.1 - 1
    linarith
  exact (((ProfileHistories.primitive_smooth shiftedRadialDomain (shiftedHeat_smooth C hh)).contDiffAt
    (shiftedRadialDomain.isOpen.mem_nhds hp)).comp p
      ((contDiffAt_snd.fst.sub contDiffAt_const).prodMk contDiffAt_fst)).neg

theorem heatPrimitive_hasDerivAt C {h} (hh : 0 < h)
    t z {s} (hs : 0 < s) :
    HasDerivAt (fun r => heatPrimitive C h (t, (r, z)))
      (-extendedHeatCoefficient C h (t, (s, z))) s := by
  have hp : (s - 1, t) ∈ shiftedRadialDomain.carrier := by
    change -1 < s - 1
    linarith
  have hd := ProfileHistories.primitive_hasDerivAt shiftedRadialDomain (shiftedHeat_smooth C hh) hp
  simpa [heatPrimitive, shiftedHeat, extendedHeatCoefficient, Function.comp_def,
    sub_add_cancel, mul_one, id_eq] using (hd.comp s ((hasDerivAt_id s).sub_const 1)).fun_neg

noncomputable def heatPotential (C h : ℝ) : VelocityField :=
  fun w => heatPrimitive C h (AxisymmetricFields.profilePoint w.1 w.2) • coordinateVector 2

theorem heatPotential_smoothAt C {h} (hh : 0 < h) {w}
    (hs : 0 < AxisymmetricFields.radialEnergy w.2) :
    ContDiffAt ℝ ∞ (heatPotential C h) w :=
  ((heatPrimitive_smoothAt C hh (p := AxisymmetricFields.profilePoint w.1 w.2) hs).comp w
    AxisymmetricFields.contDiff_profilePoint.contDiffAt).smul contDiffAt_const

/-! ## Identifying the complete summed potential in the heat exterior -/

/-! ## All terminal points away from the singular origin -/

noncomputable def nonzeroAxialExtension {a : ℕ → ℕ} (ha : StrictMono a) {h C : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : SlowBorelBase.Coefficients}
    (hd : SlowBorelBase.SmoothCoefficients d) {x : Space} (hx : x 2 ≠ 0) :
    JointResidualLimits.OneSidedExtension (potential a h C d) x :=
  SlowBaseEndpoint.anchoredPotentialNonzeroAxial ha hh hh1 hd C hx

theorem awayExtensions {a} (ha : StrictMono a) {h C R E}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R) {d}
    (hd : SlowBorelBase.SmoothCoefficients d) (hext : BaseExterior.ExteriorCoefficients d R)
    (hheat : EqOn (BaseExterior.leadingAngular h C d) (BaseExterior.heatCoefficient E h)
      (BaseExterior.exteriorDomain h R)) :
    JointResidualLimits.AwayExtensions (potential a h C d) := by
  intro x hx
  by_cases hz : x 2 = 0
  · exact (fun {a : ℕ → ℕ} ha {h C R E : ℝ}
      (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R) {d : SlowBorelBase.Coefficients}
      (hd : SlowBorelBase.SmoothCoefficients d) (hext : BaseExterior.ExteriorCoefficients d R)
      (hheat : EqOn (BaseExterior.leadingAngular h C d) (BaseExterior.heatCoefficient E h)
        (BaseExterior.exteriorDomain h R)) {x : Space}
      (hx : x 2 = 0) (hs : 0 < AxisymmetricFields.radialEnergy x) ↦ show Nonempty (JointResidualLimits.OneSidedExtension (potential a h C d) x) by
      obtain ⟨U, hU, hxU, hC, hA⟩ : ∃ U, IsOpen U ∧ (1, x) ∈ U ∧
      (∀ w ∈ U, 0 < AxisymmetricFields.radialEnergy w.2) ∧
      (∀ w ∈ U, w.1 < 1 → ∀ r ∈ uIcc (1 : ℝ) (AxisymmetricFields.radialEnergy w.2),
        (w.1, (r, w.2 2)) ∈ BaseExterior.exteriorDomain h R) := by
        let c : ℝ := min 1 (AxisymmetricFields.radialEnergy x / 2)
        have hc : 0 < c := lt_min (by norm_num) (half_pos hs)
        let b : ℝ := c / (R + 1)
        have hb : 0 < b := div_pos hc (by positivity)
        let U : Set SpaceTime := {w | AxisymmetricFields.radialEnergy x / 2 <
            AxisymmetricFields.radialEnergy w.2 ∧
          1 - w.1 < SimilarityCoordinates.forwardScalar (2 * h) (w.2 2) b}
        refine ⟨U, ((isOpen_lt continuous_const
            ((AxisymmetricFields.contDiff_radialEnergy (n := ∞)).continuous.comp continuous_snd)).inter
            (isOpen_lt (continuous_const.sub continuous_fst) (continuous_const.sub
                ((((AxisymmetricFields.projection 2).continuous.comp continuous_snd).pow 2).mul continuous_const) : Continuous (fun w : SpaceTime =>
            SimilarityCoordinates.forwardScalar (2 * h) (w.2 2) b))) : IsOpen U), (show (1, x) ∈ U by
            constructor
            · linarith
            · simpa [SimilarityCoordinates.forwardScalar, hx] using hb), ?_, ?_⟩
        · intro w hw
          exact (half_pos hs).trans hw.1
        · intro w hw ht r hr
          have hq : 0 < SimilarityProfile.q h (w.1, (r, w.2 2)) := SimilarityProfile.q_pos hh hh1 ht
          have hE : b * (R + 1) = c := div_mul_cancel₀ _ (by positivity)
          have hc1 : c ≤ 1 := min_le_left _ _
          have hD : c ≤ AxisymmetricFields.radialEnergy w.2 := (min_le_right _ _).trans hw.1.le
          have hcr : c ≤ r := (le_min hc1 hD).trans hr.1
          refine ⟨ht, ?_⟩
          change R < r / SimilarityProfile.q h (w.1, (r, w.2 2))
          apply (lt_div_iff₀ hq).2
          calc
            R * SimilarityProfile.q h (w.1, (r, w.2 2)) ≤ R * b :=
              mul_le_mul_of_nonneg_left (ModulatedExterior.coordinateQ_lt_of_forward_lt (by linarith) (by linarith)
                  hb (sub_pos.2 ht) hw.2 : SimilarityProfile.q h (w.1, (r, w.2 2)) < b).le hR
            _ < c := by linarith
            _ ≤ r := hcr
      refine ⟨{
        value := heatPotential E h
        domain := U
        isOpen := hU
        mem := hxU
        smooth := fun w hw => (heatPotential_smoothAt E hh (hC w hw)).contDiffWithinAt
        agrees := ?_ }⟩
      intro w hw
      exact ((fun {a : ℕ → ℕ} ha {h C R E : ℝ}
          (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R) {d : SlowBorelBase.Coefficients}
          (hd : SlowBorelBase.SmoothCoefficients d) (hext : BaseExterior.ExteriorCoefficients d R)
          (hheat : EqOn (BaseExterior.leadingAngular h C d) (BaseExterior.heatCoefficient E h)
            (BaseExterior.exteriorDomain h R)) {w : SpaceTime} (ht : w.1 < 1)
          (hs : 0 < AxisymmetricFields.radialEnergy w.2)
          (hA : ∀ r ∈ uIcc (1 : ℝ) (AxisymmetricFields.radialEnergy w.2),
            (w.1, (r, w.2 2)) ∈ BaseExterior.exteriorDomain h R) ↦ show potential a h C d w = heatPotential E h w by
          simp only [potential, AxisymmetricFields.potential, AxisymmetricFields.profilePoint,
            (BaseExterior.exterior_stream_zero (a := a) (C := C) hh hh1 hR hext
                (hA _ (right_mem_uIcc))), mul_zero, zero_smul, zero_add] at *
          exact congrArg (fun r => r • coordinateVector 2) ((fun {a : ℕ → ℕ} ha {h C R E : ℝ}
                (hh : 0 < h) (hh1 : h < 1 / 2) {d : SlowBorelBase.Coefficients}
                (hd : SlowBorelBase.SmoothCoefficients d) (hext : BaseExterior.ExteriorCoefficients d R)
                (hheat : EqOn (BaseExterior.leadingAngular h C d) (BaseExterior.heatCoefficient E h)
                  (BaseExterior.exteriorDomain h R)) {p : Point} (ht : p.1 < 1) (hs : 0 < p.2.1)
                (hA : ∀ r ∈ uIcc (1 : ℝ) p.2.1,
                  (p.1, (r, p.2.2)) ∈ BaseExterior.exteriorDomain h R) ↦ show gaugedSwirl a h C d p = heatPrimitive E h p by
                let f : ℝ → ℝ := fun r => SlowBorelBase.swirlPotential a h C d (p.1, (r, p.2.2)) -
                  heatPrimitive E h (p.1, (r, p.2.2))
                have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (show ∀ r ∈ uIcc (1 : ℝ) p.2.1, HasDerivAt f 0 r by
                    intro r hr
                    have hB : 0 < r := (lt_min (by norm_num : (0 : ℝ) < 1) hs).trans_le hr.1
                    have hK : DifferentiableAt ℝ (SlowBorelBase.swirlPotential a h C d) (p.1, (r, p.2.2)) :=
                      (SlowBorelBase.physicalProfile_smoothAt (p := (p.1, (r, p.2.2))) ha hh hh1
                        (SlowBorelBase.bundleComponent_smooth hd C 1) _ ht).differentiableAt (by simp)
                    have hKd := radial_slice_hasDerivAt hK
                    rw [BaseExterior.exterior_swirl_derivative ha hh hh1 hd hext (hA r hr),
                      hheat (hA r hr)] at hKd
                    have hHd := heatPrimitive_hasDerivAt E hh p.1 p.2.2 hB
                    rw [(fun (C h : ℝ) {p : Point}
                      (ht : p.1 ≤ 1) (hs : 0 < p.2.1) ↦ show extendedHeatCoefficient C h p = BaseExterior.heatCoefficient C h p by
                        rw [BaseExterior.heatCoefficient_eq]
                        unfold extendedHeatCoefficient TerminalStress.physicalHeat RadialHeatProfile.spatialProfile
                        rw [HeatProfileExtension.extension_eq_profile (1 + h)
                          (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 ht)) hs.le)]) (p := (p.1, (r, p.2.2))) E h ht.le hB] at hHd
                    have he := hKd.fun_sub hHd
                    simp only [sub_self] at he
                    exact he)
                  (intervalIntegrable_const : IntervalIntegrable (fun _ => (0 : ℝ)) volume 1 p.2.1)
                simp only [intervalIntegral.integral_zero, f, (fun (C h t z : ℝ) ↦ show heatPrimitive C h (t, (1, z)) = 0 by simp [heatPrimitive, ProfileHistories.primitive]), sub_zero] at hi
                change SlowBorelBase.swirlPotential a h C d p -
                  SlowBorelBase.swirlPotential a h C d (p.1, (1, p.2.2)) = heatPrimitive E h p
                linarith) ha hh hh1 hd hext hheat
              (p := AxisymmetricFields.profilePoint w.1 w.2) ht hs hA)) ha hh hh1 hR hd hext hheat hw.2.1
        (hC w hw.1) (hA w hw.1 hw.2.1)).symm) ha hh hh1 hR hd hext hheat hz
      (SlowBaseEndpoint.radialEnergy_pos_of_nonzero_of_axial_zero hx hz)
  · exact ⟨nonzeroAxialExtension ha hh hh1 hd hz⟩

theorem realized_awayExtensions {F}
    (W : NominalProfile.Witness F) {D}
    (Q : ProfileHistories.Profiles D) {S} {lo hi}
    (M : AssembledSlowBase.FiniteModification W Q S lo hi)
    {s : GlobalSlowProfiles.Scheme S F.data.h W.axis.normalization}
    {d} (hd : ModulatedExterior.RealizesScheme s M.contains d)
    (hbase : s.base = (AssembledSlowBase.modifiedScheme W Q M).base)
    (houter : s.B = AssembledSlowBase.nominalOuterRadius W)
    (hds : SlowBorelBase.SmoothCoefficients d) {a} (ha : StrictMono a) :
    JointResidualLimits.AwayExtensions (potential a F.data.h W.axis.normalization d) :=
  awayExtensions ha F.data.h_pos F.data.h_lt_half (BaseExterior.nominalExteriorRadius_pos W).le
    hds (ModulatedExterior.realized_exterior_coefficients W Q M hd hbase houter)
    (fun _ hp => ModulatedExterior.realized_angular_pure_heat W Q M hd hbase hp)

section FinalBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

/-- The actual entrance-aligned slow base with its selected cutoff schedule,
in the anchored gauge. -/
noncomputable def finalPotential (upper : ℝ) (B : ℕ) : VelocityField :=
  potential (FinalSlowBase.scales H v upper B) F.data.h W.axis.normalization
    (FinalSlowBase.coefficients H v)

theorem finalPotential_smooth upper B :
    ContDiffOn ℝ ∞ (finalPotential H v upper B) BaseResidual.past :=
  potential_smooth (FinalSlowBase.scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
    (FinalSlowBase.coefficients_smooth H v)

theorem finalPotential_sameCurl upper B {w} (ht : w.1 < 1) :
    SpatialCurl.spatialCurl (finalPotential H v upper B) w = FinalSlowBase.velocity H v upper B w :=
  spatialCurl_potential (FinalSlowBase.scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
    (FinalSlowBase.coefficients_smooth H v) ht

theorem finalPotential_awayExtensions upper B :
    JointResidualLimits.AwayExtensions (finalPotential H v upper B) :=
  realized_awayExtensions W v.profiles v.finiteModification
    (FinalSlowBase.realizesScheme H v) (EntranceAlignedBase.modulated_base_eq H v)
    (EntranceAlignedBase.modulated_outer H v) (FinalSlowBase.coefficients_smooth H v)
    (FinalSlowBase.scales_strictMono H v upper B)

end FinalBase

end NavierStokes.TailGaugePotential
