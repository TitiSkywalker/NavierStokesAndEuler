module

public import NavierStokes.ModulatedCone
public import NavierStokes.MatchingConeBounds
public import NavierStokes.RepairConeBounds
public import NavierStokes.TerminalHistoryBridge
public import NavierStokes.PreparedOutgoing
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
public import Std.Data.DTreeMap.Internal.Balancing
public import NavierStokes.HeatSwitchCone
public import NavierStokes.MatchingDebtBounds
public import NavierStokes.NominalProfile
public import NavierStokes.OutgoingCone
public import NavierStokes.TrueConeLoop
open Real

@[expose] public section

/-!
# Cone coordinates of one actual nominal profile

The physical coordinates below are computed from the genuine smooth profile
and its axis-integrated histories. The outgoing convention for axial shear
has the opposite sign to the signed shear used by the modulation theorem.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.ProfileHistories
open NavierStokes.OutgoingProfile
open NavierStokes.NominalProfile (AxisStage Controls SmallDebt)
open NavierStokes.StressActivation

namespace NavierStokes.NominalConeAssembly
open scoped Topology ContDiff

noncomputable def IsTrue {D : RadialDomain} (P : Profiles D) (h : ℝ) (p : Point) : Prop :=
  ActivationContinuation.IsRelaxed P h p ∧
    2 < ActivationContinuation.shearSize
      (ActivationContinuation.shearA P p) (ActivationContinuation.shearB P p)

theorem isTrue_iff_loop {D} (P : Profiles D) h p :
    IsTrue P h p ↔ TrueConeLoop.InTrueCone (ReferenceBounds.p1 P h p)
      (ReferenceBounds.p2 P h p) (ActivationContinuation.shearA P p)
      (ActivationContinuation.shearB P p) := by
  constructor
  · rintro ⟨hc, hv⟩
    exact ⟨hc.first_positive, hv, hc.projection_positive, hc.cone⟩
  · rintro ⟨ha, hv, hp, hc⟩
    exact ⟨⟨ha, hp, hc⟩, hv⟩

theorem p1_eq_stock {D} (P : Profiles D) h p :
    ReferenceBounds.p1 P h p = ActivationStocks.profileStockOne P h p := rfl

theorem p2_eq_stock {D} (P : Profiles D) h p :
    ReferenceBounds.p2 P h p = ActivationStocks.profileStockTwo P h p := by
  unfold ReferenceBounds.p2 ReferenceBounds.ns ActivationStocks.profileStockTwo
  ring

/-! ## Local smooth coordinates for the modulation annulus -/

noncomputable def tilt {D : RadialDomain} (P : Profiles D) (p : Point) : ℝ :=
  ActivationContinuation.shearB P p / ActivationContinuation.shearA P p

theorem physicalE_smoothAt {D} (P : Profiles D) {p}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) : ContDiffAt ℝ ∞ P.E p :=
  ((contDiffAt_const.mul contDiffAt_fst).sqrt (by positivity)).mul
    (P.f_smooth.contDiffAt (D.isOpen.mem_nhds hp))

theorem shears_smoothAt {D} (P : Profiles D) {p}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0) :
    ContDiffAt ℝ ∞ (ActivationContinuation.shearA P) p ∧
      ContDiffAt ℝ ∞ (ActivationContinuation.shearB P) p := ⟨((contDiffAt_const.mul contDiffAt_fst).mul ((radialPartial_smooth D P.f_smooth).contDiffAt (D.isOpen.mem_nhds hp))).div (P.f_smooth.contDiffAt (D.isOpen.mem_nhds hp)) hf,
    ((contDiffAt_const.mul contDiffAt_fst).mul ((radialPartial_smooth D P.U_smooth).contDiffAt (D.isOpen.mem_nhds hp))).div
      (physicalE_smoothAt P hp hX) (P.E_ne_zero hX hf)⟩

theorem stocks_smoothAt {D} (P : Profiles D) h {p}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0)
    (hL : NaturalAxisData.L h p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (ReferenceBounds.p1 P h) p ∧
      ContDiffAt ℝ ∞ (ReferenceBounds.p2 P h) p := by
  have hLc : ContDiffAt ℝ ∞ (fun q => NaturalAxisData.L h q.2) p :=
    contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_const).mul (contDiffAt_snd.pow 2))
  exact ⟨(contDiffAt_fst.mul (P.angularLag_smoothAt h hp hX.ne' (P.H_ne_zero hX.ne' hf))).div hLc hL,
    (contDiffAt_fst.mul ((P.axialLag_smoothAt h hp hX.ne').div hLc hL)).div
      (physicalE_smoothAt P hp hX) (P.E_ne_zero hX hf)⟩

theorem cone_coordinates_smoothAt {D} (P : Profiles D) h {p}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0)
    (ha : ActivationContinuation.shearA P p ≠ 0) (hL : NaturalAxisData.L h p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (ActivationContinuation.shearA P) p ∧
      ContDiffAt ℝ ∞ (tilt P) p ∧
      ContDiffAt ℝ ∞ (ReferenceBounds.p1 P h) p ∧
      ContDiffAt ℝ ∞ (ReferenceBounds.p2 P h) p := by
  have hs := shears_smoothAt P hp hX hf
  exact ⟨hs.1, hs.2.div hs.1 ha, stocks_smoothAt P h hp hX hf hL⟩

/-- The endpoint is included: equality on the left determines the radial
derivative because both fields are genuinely differentiable there. -/
theorem radialPartial_of_left {D D' : RadialDomain} {F G : Field}
    (hF : ContDiffOn ℝ ∞ F D.carrier) (hG : ContDiffOn ℝ ∞ G D'.carrier)
    {R} {p} (hp : p ∈ D.carrier) (hq : p ∈ D'.carrier)
    (hR : p.1 ≤ R) (he : ∀ x ≤ R, F (x, p.2) = G (x, p.2)) :
    radialPartial F p = radialPartial G p := (uniqueDiffOn_Iic R p.1 hR).eq_deriv _
    (radialPartial_hasDerivAt D hF hp).hasDerivWithinAt
    ((radialPartial_hasDerivAt D' hG hq).hasDerivWithinAt.congr_of_mem he hR)

theorem coordinates_of_prefix {D D'} (P : Profiles D) (Q : Profiles D')
    h {J} (hJ : IsOpen J) {R}
    (h0 : P.pressure0 = Q.pressure0)
    (hf : ∀ p, p.2 ∈ J → p.1 ≤ R → P.f p = Q.f p)
    (hu : ∀ p, p.2 ∈ J → p.1 ≤ R → P.U p = Q.U p)
    {p} (hp : p ∈ D.carrier) (hq : p ∈ D'.carrier)
    (hX : 0 < p.1) (hR : p.1 ≤ R) (heta : p.2 ∈ J) (hfne : Q.f p ≠ 0) :
    ActivationContinuation.shearA P p = ActivationContinuation.shearA Q p ∧
      ActivationContinuation.shearB P p = ActivationContinuation.shearB Q p ∧
      ReferenceBounds.p1 P h p = ReferenceBounds.p1 Q h p ∧
      ReferenceBounds.p2 P h p = ReferenceBounds.p2 Q h p := by
  have hfv := hf p heta hR
  have hs := ActivationStocks.profiles_stocks_congr P Q h hJ heta hp hq hX hfv hfne (hu p heta hR)
    (fun r eta he => (fun {D D' : RadialDomain} (P : Profiles D) (Q : Profiles D')
      {J : Set ℝ} {R : ℝ} (h0 : P.pressure0 = Q.pressure0)
      (hf : ∀ p : Point, p.2 ∈ J → p.1 ≤ R → P.f p = Q.f p)
      (hu : ∀ p : Point, p.2 ∈ J → p.1 ≤ R → P.U p = Q.U p)
      r {X eta : ℝ} (hX : 0 ≤ X) (hR : X ≤ R) (heta : eta ∈ J) ↦ show profileHistory P r (X, eta) = profileHistory Q r (X, eta) by
        apply ActivationStocks.profileHistory_congr_across P Q r hX
        · cases r <;> simp [profileInitial, h0]
        · intro x hx
          exact hf (x, eta) heta (hx.2.trans hR)
        · intro x hx
          exact hu (x, eta) heta (hx.2.trans hR)) P Q h0 hf hu r hX.le hR he)
  refine ⟨?_, ?_, hs.1, ?_⟩
  · grind [ActivationContinuation.shearA, radialPartial_of_left, P.f_smooth, Q.f_smooth]
  · grind [ActivationContinuation.shearB, Profiles.E, radialPartial_of_left, P.U_smooth, Q.U_smooth]
  · simpa [p2_eq_stock] using hs.2

theorem relaxed_of_coordinates {D D'} (P : Profiles D) (Q : Profiles D')
    {h} {p}
    (he : ActivationContinuation.shearA P p = ActivationContinuation.shearA Q p ∧
      ActivationContinuation.shearB P p = ActivationContinuation.shearB Q p ∧
      ReferenceBounds.p1 P h p = ReferenceBounds.p1 Q h p ∧
      ReferenceBounds.p2 P h p = ReferenceBounds.p2 Q h p)
    (hc : ActivationContinuation.IsRelaxed Q h p) : ActivationContinuation.IsRelaxed P h p := by
  unfold ActivationContinuation.IsRelaxed at *
  rwa [he.1, he.2.1, he.2.2.1, he.2.2.2]

noncomputable def historyIndex (r : HistoryRow) : Fin 5 := by
  classical
  exact if r = .mass then 0 else if r = .angular then 1 else
    if r = .transport then 2 else if r = .energy then 3 else 4

attribute [local simp] historyIndex

@[simp] theorem historyIndex_mass : historyIndex .mass = 0 := by simp
@[simp] theorem historyIndex_angular : historyIndex .angular = 1 := by simp
@[simp] theorem historyIndex_transport : historyIndex .transport = 2 := by simp
@[simp] theorem historyIndex_energy : historyIndex .energy = 3 := by simp
@[simp] theorem historyIndex_pressure : historyIndex .pressure = 4 := by simp

namespace Witness
open scoped Topology ContDiff

variable {F : Profile} (W : NominalProfile.Witness F)

theorem f_positive {p} (hX : 0 < p.1) (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    0 < W.profiles.f p := by
  have he := W.E_positive hX heta
  rw [W.E_eq_sqrt_f hX] at he
  exact pos_of_mul_pos_right he (sqrt_nonneg _)

theorem prefix_f {p} (hp : p.1 ≤ W.controls.heatJoin) :
    W.profiles.f p = (W.controls.profiles W.separated).f p := by
  change W.controls.extendedf W.heat.coefficients p = W.controls.f p
  by_cases hXi : p.1 ≤ NominalProfile.Xi
  · simp [Controls.extendedf, ite_eq_left hXi]
  · rw [Controls.extendedf, ite_eq_right hXi,
      W.controls.extendedE_before W.heat.coefficients hp, Controls.f, ite_eq_right hXi]

theorem prefix_relaxed {p} (hX : 0 < p.1) (hR : p.1 ≤ W.controls.heatJoin)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hc : ActivationContinuation.IsRelaxed (W.controls.profiles W.separated) F.data.h p) :
    ActivationContinuation.IsRelaxed W.profiles F.data.h p := by
  have hf : W.controls.f p ≠ 0 := by
    change (W.controls.profiles W.separated).f p ≠ 0
    rw [← prefix_f W hR]
    exact (f_positive W hX heta).ne'
  exact relaxed_of_coordinates W.profiles (W.controls.profiles W.separated)
    ((fun {p : Point} hp
      hX hR
      hf ↦ ((coordinates_of_prefix W.profiles (W.controls.profiles W.separated) F.data.h isOpen_univ rfl
        (fun _ _ hq => prefix_f W hq) (fun _ _ _ => rfl) hp hp.1 hX hR (mem_univ _) hf) : ActivationContinuation.shearA W.profiles p =
          ActivationContinuation.shearA (W.controls.profiles W.separated) p ∧
        ActivationContinuation.shearB W.profiles p =
          ActivationContinuation.shearB (W.controls.profiles W.separated) p ∧
        ReferenceBounds.p1 W.profiles F.data.h p =
          ReferenceBounds.p1 (W.controls.profiles W.separated) F.data.h p ∧
        ReferenceBounds.p2 W.profiles F.data.h p =
          ReferenceBounds.p2 (W.controls.profiles W.separated) F.data.h p)) (W.domain_contains hX.le heta) hX hR hf) hc

theorem seed_coordinates {p} (hX : 0 < p.1) (hXi : p.1 ≤ NominalProfile.Xi)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    ActivationContinuation.shearA W.profiles p = ActivationContinuation.shearA W.controls.seedProfiles p ∧
      ActivationContinuation.shearB W.profiles p = ActivationContinuation.shearB W.controls.seedProfiles p ∧
      ReferenceBounds.p1 W.profiles F.data.h p = ReferenceBounds.p1 W.controls.seedProfiles F.data.h p ∧
      ReferenceBounds.p2 W.profiles F.data.h p = ReferenceBounds.p2 W.controls.seedProfiles F.data.h p := by
  apply coordinates_of_prefix W.profiles W.controls.seedProfiles F.data.h isOpen_univ rfl
    (fun q _ hq => (W.controls.extended_seed_fields W.heat.coefficients W.separated hq).1)
    (fun q _ hq => (W.controls.extended_seed_fields W.heat.coefficients W.separated hq).2)
    (W.domain_contains hX.le heta) _ hX hXi (mem_univ _)
  · exact (W.controls.seedF_positive (NominalProfile.physical_band_in_parameterInterval heta) hX.le).ne'
  · exact ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg W.axis.scale_pos.le hX.le),
      NominalProfile.physical_band_in_parameterInterval heta⟩

theorem seed_relaxed {p} (hX : 0 < p.1) (hXi : p.1 ≤ NominalProfile.Xi)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hc : ActivationContinuation.IsRelaxed W.controls.seedProfiles F.data.h p) :
    ActivationContinuation.IsRelaxed W.profiles F.data.h p :=
  relaxed_of_coordinates W.profiles W.controls.seedProfiles (seed_coordinates W hX hXi heta) hc

theorem seed_true {p} (hX : 0 < p.1) (hXi : p.1 ≤ NominalProfile.Xi)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hc : IsTrue W.controls.seedProfiles F.data.h p) : IsTrue W.profiles F.data.h p := by
  refine ⟨seed_relaxed W hX hXi heta hc.1, ?_⟩
  rw [(seed_coordinates W hX hXi heta).1, (seed_coordinates W hX hXi heta).2.1]
  exact hc.2

theorem continuation_relaxed {N} {eps T}
    (w : ActivationContinuation.ContinuationWitness W.axis.natural W.axis.scale_pos W.axis.small
      F.axisDatum_contDiff N eps) hT
    (hc : W.controls = Controls.ofContinuation W.axis w T hT)
    {p} (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hX : p.1 ∈ Icc w.parameters.startRadius (110 : ℝ)) :
    ActivationContinuation.IsRelaxed W.profiles F.data.h p := by
  apply seed_relaxed W (w.parameters.startRadius_pos.trans_le hX.1) hX.2 heta
  rw [(show W.controls.seedProfiles = w.parameters.profiles by rw [hc]; rfl)]
  exact w.relaxed p heta hX

theorem history_after r {X eta}
    (hX : W.controls.heatJoin ≤ X) (heta : eta ∈ HeatedOutgoing.parameterDomain) :
    profileHistory W.profiles r (X, eta) = profileInitial W.profiles r eta +
      NominalProfile.moments (HeatedOutgoing.U F W.controls.radius)
        (HeatedOutgoing.E F W.controls.radius W.heat.physical.coefficients) X eta (historyIndex r) := by
  rw [(fun {D : RadialDomain} (P : Profiles D) 
   {X eta : ℝ} (hX : 0 ≤ X) ↦ show profileHistory P r (X, eta) = profileInitial P r eta +
   NominalProfile.moments P.U P.E X eta (historyIndex r) by
      rw [profileHistory_eq_initial_add_primitive]
      congr 1
      rw [primitive, intervalIntegral.integral_of_le hX]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change profileDensity P r (x, eta) =
        NominalProfile.density (fun t => P.U (t, eta)) (fun t => P.E (t, eta)) x (historyIndex r)
      rw [(fun {D : RadialDomain} (P : Profiles D) r p ↦ show profileDensity P r p = NominalProfile.regularDensity P p (historyIndex r) by
          cases r <;> simp [historyIndex_mass, historyIndex_angular, historyIndex_transport,
            historyIndex_energy, historyIndex_pressure] <;> rfl)]
      exact congrArg (fun q => q (historyIndex r))
        (NominalProfile.regularDensity_eq P hx.1 eta).symm) W.profiles (W.controls.heatJoin_pos.le.trans hX),
    (fun (X eta : ℝ) ↦ show NominalProfile.moments W.profiles.U W.profiles.E X eta =
        NominalProfile.moments W.U W.E X eta by
        ext i
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        have he : W.profiles.E (x, eta) = W.E (x, eta) := (W.E_eq_sqrt_f hx.1).symm
        simp [NominalProfile.density, he]
        rfl), W.moments_after hX heta]

end Witness

/-! ## Literal physical moments in the logarithmic chart -/

noncomputable def chart (XR : ℝ) (p : Point) : Point := (XR * exp p.1, p.2)

theorem chart_positive {XR} (hXR : 0 < XR) p : 0 < (chart XR p).1 :=
  mul_pos hXR (exp_pos _)

theorem integral_log_chart (f : ℝ → ℝ) {XR} (hXR : 0 < XR) y :
    (∫ x in Ioc 0 (XR * exp y), f x) =
      XR * ∫ t in Iic y, exp t * f (XR * exp t) := by
  calc
    _ = ∫ x in Ioc 0 (XR * exp y), (fun v => f (XR * v)) (x / XR) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      dsimp
      rw [mul_div_cancel₀ x hXR.ne']
    _ = XR * ∫ v in Ioc 0 (exp y), f (XR * v) := by
      simpa [mul_div_cancel_left₀ _ hXR.ne'] using
        OutgoingDilation.integral_dilate_Ioc (fun v => f (XR * v)) XR (XR * exp y) hXR
    _ = _ := by
      rw [← image_exp_Iic,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
          (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn]
      simp [abs_of_pos (exp_pos _), smul_eq_mul]

theorem sqrt_chart {XR} (hXR : 0 < XR) y :
    sqrt (2 * (XR * exp y)) = sqrt (2 * XR) * exp (y / 2) := by grind [← mul_assoc, sqrt_mul, exp_half]

theorem outgoing_U_chart F {XR} (hXR : 0 < XR) p :
    OutgoingDilation.U F XR (chart XR p) = F.logU p := by
  simp [chart, OutgoingDilation.U, Profile.U,
    mul_div_cancel_left₀ _ hXR.ne', log_exp, Prod.eta]

namespace Witness
open scoped Topology ContDiff

variable {F : Profile} (W : NominalProfile.Witness F)

theorem log_histories {p} (hp : W.controls.heatJoin ≤ (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    W.profiles.M (chart W.controls.radius p) = W.controls.radius * OutgoingHistories.M F.data F.amp p ∧
    W.profiles.I (chart W.controls.radius p) = (W.controls.radius * sqrt (2 * W.controls.radius)) *
      HeatSwitchCone.logI F W.controls.radius W.heat.coefficients p ∧
    W.profiles.J (chart W.controls.radius p) = (W.controls.radius * sqrt (2 * W.controls.radius)) *
      OutgoingHistories.J F.reset F.amp p ∧
    W.profiles.S (chart W.controls.radius p) = W.controls.radius *
      HeatSwitchCone.logS F W.controls.radius W.heat.coefficients p := by
  have hm := history_after W .mass hp heta
  have hi := history_after W .angular hp heta
  have hj := history_after W .transport hp heta
  have hs := history_after W .energy hp heta
  simp [profileHistory, profileInitial, historyIndex_mass, historyIndex_angular,
    historyIndex_transport, historyIndex_energy, zero_add] at hm hi hj hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hm.trans ((fun F {XR : ℝ} (hXR : 0 < XR) (y eta : ℝ) ↦ show OutgoingDilation.M F XR eta (XR * exp y) =
          XR * OutgoingHistories.M F.data F.amp (y, eta) by
        unfold OutgoingDilation.M
        rw [integral_log_chart _ hXR, OutgoingHistories.M_eq_integral F.data F.amp_contDiff]
        congr 1
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change exp t * OutgoingDilation.U F XR (chart XR (t, eta)) = _
        rw [outgoing_U_chart F hXR]
        rfl) F W.controls.radius_pos p.1 p.2)
  · exact hi.trans ((fun F {XR : ℝ} (hXR : 0 < XR)
        coef {eta : ℝ} (heta : eta ∈ HeatedOutgoing.parameterDomain)
        y ↦ show NominalProfile.moments (HeatedOutgoing.U F XR) (HeatedOutgoing.E F XR coef)
          (XR * exp y) eta 1 =
          (XR * sqrt (2 * XR)) * HeatSwitchCone.logI F XR coef (y, eta) by
        change (∫ x in Ioc 0 (XR * exp y), sqrt (2 * x) * HeatedOutgoing.E F XR coef (x, eta)) = _
        rw [integral_log_chart _ hXR, (HeatSwitchCone.logI_eq_past_integral F hXR coef heta y).2,
          mul_assoc]
        congr 1
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change exp t * (sqrt (2 * (XR * exp t)) * HeatedOutgoing.E F XR coef (XR * exp t, eta)) = _
        dsimp
        rw [sqrt_chart hXR, show 3 * t / 2 = t + t / 2 by ring, exp_add]
        unfold HeatSwitchCone.logE
        ring) F W.controls.radius_pos W.heat.coefficients heta p.1)
  · exact hj.trans ((fun F {XR : ℝ} (hXR : 0 < XR)
        coef (y eta : ℝ) ↦ show NominalProfile.moments (HeatedOutgoing.U F XR) (HeatedOutgoing.E F XR coef)
          (XR * exp y) eta 2 =
          (XR * sqrt (2 * XR)) * OutgoingHistories.J F.reset F.amp (y, eta) by
        rw [(show NominalProfile.moments (HeatedOutgoing.U F XR) (HeatedOutgoing.E F XR coef)
            (XR * exp y) eta 2 = HeatedOutgoing.J F XR coef eta (XR * exp y) by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro x _
            change HeatedOutgoing.U F XR (x, eta) * sqrt (2 * x) * HeatedOutgoing.E F XR coef (x, eta) = _
            unfold HeatedOutgoing.H
            ring), HeatedOutgoing.J_unchanged F XR coef eta _ hXR, (fun F {XR : ℝ} (hXR : 0 < XR) (y eta : ℝ) ↦ show OutgoingDilation.J F XR eta (XR * exp y) =
              (XR * sqrt (2 * XR)) * OutgoingHistories.J F.reset F.amp (y, eta) by
            unfold OutgoingDilation.J
            rw [integral_log_chart _ hXR, OutgoingHistories.J_eq_integral F.reset F.amp_contDiff, mul_assoc]
            congr 1
            rw [← integral_const_mul]
            apply setIntegral_congr_fun measurableSet_Iic
            intro t _
            change exp t * (OutgoingDilation.H F XR (chart XR (t, eta)) *
              OutgoingDilation.U F XR (chart XR (t, eta))) = _
            rw [outgoing_U_chart F hXR]
            unfold OutgoingDilation.H
            rw [(fun F {XR : ℝ} (hXR : 0 < XR) p ↦ show OutgoingDilation.E F XR (chart XR p) = F.logE p by
                simp [chart, OutgoingDilation.E, Profile.E,
                  mul_div_cancel_left₀ _ hXR.ne', log_exp, Prod.eta]) F hXR]
            change exp t * ((sqrt (2 * (XR * exp t)) * F.logE (t, eta)) * F.logU (t, eta)) = _
            dsimp
            rw [sqrt_chart hXR, show 3 * t / 2 = t + t / 2 by ring, exp_add]
            dsimp [Profile.logE, Profile.logU,
              OutgoingHistories.E, OutgoingHistories.U]
            ring) F hXR]) F W.controls.radius_pos W.heat.coefficients p.1 p.2)
  · exact hs.trans ((fun F {XR : ℝ} (hXR : 0 < XR)
        coef {eta : ℝ} (heta : eta ∈ HeatedOutgoing.parameterDomain)
        y ↦ show NominalProfile.moments (HeatedOutgoing.U F XR) (HeatedOutgoing.E F XR coef)
          (XR * exp y) eta 3 = XR * HeatSwitchCone.logS F XR coef (y, eta) by
        change (∫ x in Ioc 0 (XR * exp y), HeatedOutgoing.U F XR (x, eta) ^ 2 -
          HeatedOutgoing.E F XR coef (x, eta) ^ 2 / 2) = _
        rw [integral_log_chart _ hXR, (HeatSwitchCone.logS_eq_past_integral F hXR coef heta y).2]
        congr 1
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change exp t * (OutgoingDilation.U F XR (chart XR (t, eta)) ^ 2 -
          HeatSwitchCone.logE F XR coef (t, eta) ^ 2 / 2) = _
        rw [outgoing_U_chart F hXR]) F W.controls.radius_pos W.heat.coefficients heta p.1)

theorem log_pressure {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    W.profiles.pressure (chart W.controls.radius p) =
      HeatSwitchCone.logPi F W.controls.radius W.heat.coefficients p := (W.heat_agreement hp heta).2.2.trans
    (HeatSwitchCone.logPi_eq_canonical F W.heat.physical p heta).symm

end Witness

theorem parameterPartial_eq_scaled_within {D : RadialDomain} {f g : Field}
    (hf : ContDiffOn ℝ ∞ f D.carrier) {X y eta k} (hp : (X, eta) ∈ D.carrier)
    (heta : eta ∈ HeatedOutgoing.parameterDomain) (hk : k ≠ 0)
    (he : ∀ xi ∈ HeatedOutgoing.parameterDomain, f (X, xi) = k * g (y, xi)) :
    parameterPartial f (X, eta) = k *
      derivWithin (fun xi => g (y, xi)) HeatedOutgoing.parameterDomain eta := by
  rw [(show HasDerivWithinAt (fun xi => g (y, xi)) (parameterPartial f (X, eta) / k)
      HeatedOutgoing.parameterDomain eta by
      apply ((parameterPartial_hasDerivAt D hf hp).div_const k).hasDerivWithinAt.congr_of_mem _ heta
      intro xi hxi
      apply (eq_div_iff hk).2
      calc
        g (y, xi) * k = k * g (y, xi) := mul_comm _ _
        _ = f (X, xi) := (he xi hxi).symm).derivWithin (uniqueDiffOn_Icc (by norm_num) eta heta)]
  field_simp

theorem smooth_parameterWithin_eq_dEta {g : Field} (hg : ContDiff ℝ ∞ g)
    {p} (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    derivWithin (fun xi => g (p.1, xi)) HeatedOutgoing.parameterDomain p.2 =
      OutgoingHistories.dEta g p :=
  (OutgoingHistories.dEta_hasDerivAt hg p).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num) p.2 heta)

theorem shear_dilation_cancel {r z f} (hr : r ≠ 0) (hz : z ≠ 0) (hf : f ≠ 0)
    (X df : ℝ) :
    -2 * X * df / f = 1 - 2 * (r * (z * (1 / 2)) * f + r * z * (df * X)) / (r * z * f) := by grind [mul_div_mul_left _ _ (mul_ne_zero hr hz), mul_div_mul_left, mul_ne_zero]

theorem modulated_shears_eq {D} (P : Profiles D) {p}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0) :
    ModulatedCone.angularShear P.E p = ActivationContinuation.shearA P p ∧
      ModulatedCone.signedAxialShear P.E P.U p = ActivationContinuation.shearB P p := by
  have hr : sqrt (2 * p.1) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hd := ((hasDerivAt_sqrt (show 2 * p.1 ≠ 0 by positivity)).comp p.1
    ((hasDerivAt_id p.1).const_mul 2)).fun_mul (radialPartial_hasDerivAt D P.f_smooth hp)
  dsimp [comp_def, id_eq] at hd
  constructor
  · unfold ModulatedCone.angularShear ActivationContinuation.shearA
    change 1 - 2 * p.1 * deriv (fun x => sqrt (2 * x) * P.f (x, p.2)) p.1 /
      (sqrt (2 * p.1) * P.f p) = _
    rw [hd.deriv]
    exact (fun {r f X : ℝ} (hr : r ≠ 0) (hf : f ≠ 0)
      (hsq : r ^ 2 = 2 * X) df ↦ show 1 - 2 * X * (1 / (2 * r) * (2 * 1) * f + r * df) / (r * f) = -2 * X * df / f by
        rw [(show X = r ^ 2 / 2 by linarith)]
        field_simp ; ring) hr hf (sq_sqrt (show 0 ≤ 2 * p.1 by positivity)) _
  · unfold ModulatedCone.signedAxialShear ActivationContinuation.shearB
    rw [(radialPartial_hasDerivAt D P.U_smooth hp).deriv]
    ring

namespace Witness
open scoped Topology ContDiff

variable {F : Profile} (W : NominalProfile.Witness F)

theorem log_history_parameters {p}
    (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    parameterPartial W.profiles.M (chart W.controls.radius p) = W.controls.radius *
        OutgoingHistories.dEta (OutgoingHistories.M F.data F.amp) p ∧
    parameterPartial W.profiles.I (chart W.controls.radius p) =
      (W.controls.radius * sqrt (2 * W.controls.radius)) *
        derivWithin (fun eta => HeatSwitchCone.logI F W.controls.radius W.heat.coefficients (p.1, eta))
          HeatedOutgoing.parameterDomain p.2 ∧
    parameterPartial W.profiles.J (chart W.controls.radius p) =
      (W.controls.radius * sqrt (2 * W.controls.radius)) *
        OutgoingHistories.dEta (OutgoingHistories.J F.reset F.amp) p ∧
    parameterPartial W.profiles.S (chart W.controls.radius p) = W.controls.radius *
        derivWithin (fun eta => HeatSwitchCone.logS F W.controls.radius W.heat.coefficients (p.1, eta))
          HeatedOutgoing.parameterDomain p.2 ∧
    parameterPartial W.profiles.pressure (chart W.controls.radius p) =
        derivWithin (fun eta => HeatSwitchCone.logPi F W.controls.radius W.heat.coefficients (p.1, eta))
          HeatedOutgoing.parameterDomain p.2 := by
  have hA := W.domain_contains (chart_positive W.controls.radius_pos p).le heta
  have hB : W.controls.radius * sqrt (2 * W.controls.radius) ≠ 0 :=
    mul_ne_zero W.controls.radius_pos.ne'
      (sqrt_pos.2 (mul_pos (by norm_num) W.controls.radius_pos)).ne'
  have hm := parameterPartial_eq_scaled_within W.profiles.M_smooth hA heta W.controls.radius_pos.ne'
    (fun eta he => (log_histories W (p := (p.1, eta)) hp.le he).1)
  have hj := parameterPartial_eq_scaled_within W.profiles.J_smooth hA heta hB
    (fun eta he => (log_histories W (p := (p.1, eta)) hp.le he).2.2.1)
  have hP := parameterPartial_eq_scaled_within W.profiles.pressure_smooth hA heta
    (show (1 : ℝ) ≠ 0 by norm_num) (fun eta he => by
      simp [one_mul]
      exact log_pressure W (p := (p.1, eta)) hp he)
  rw [smooth_parameterWithin_eq_dEta (OutgoingHistories.M_smooth F.data F.amp_contDiff) heta] at hm
  rw [smooth_parameterWithin_eq_dEta (OutgoingHistories.J_smooth F.reset F.amp_contDiff) heta] at hj
  simp [one_mul] at hP
  exact ⟨hm, (parameterPartial_eq_scaled_within W.profiles.I_smooth hA heta hB
      (fun eta he => (log_histories W (p := (p.1, eta)) hp.le he).2.1)), hj, (parameterPartial_eq_scaled_within W.profiles.S_smooth hA heta W.controls.radius_pos.ne'
      (fun eta he => (log_histories W (p := (p.1, eta)) hp.le he).2.2.2)), hP⟩

theorem log_fields {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    W.profiles.U (chart W.controls.radius p) = F.logU p ∧
    W.profiles.E (chart W.controls.radius p) = HeatSwitchCone.logE F W.controls.radius W.heat.coefficients p ∧
    W.profiles.H (chart W.controls.radius p) = sqrt (2 * W.controls.radius) * exp (p.1 / 2) *
      HeatSwitchCone.logE F W.controls.radius W.heat.coefficients p := by
  have hx := chart_positive W.controls.radius_pos p
  have he : W.profiles.E (chart W.controls.radius p) =
      HeatSwitchCone.logE F W.controls.radius W.heat.coefficients p :=
    (W.E_eq_sqrt_f hx).symm.trans (W.heat_agreement hp heta).2.1
  refine ⟨(W.U_outgoing hp).trans (outgoing_U_chart F W.controls.radius_pos p), he, ?_⟩
  rw [(show W.profiles.H (chart W.controls.radius p) =
      sqrt (2 * (chart W.controls.radius p).1) * W.profiles.E (chart W.controls.radius p) by
      dsimp [Profiles.H, Profiles.E]
      rw [← mul_assoc, mul_self_sqrt (mul_nonneg (by norm_num) hx.le)]), he]
  exact congrArg (· * HeatSwitchCone.logE F W.controls.radius W.heat.coefficients p)
    (sqrt_chart W.controls.radius_pos p.1)

theorem log_transport {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    W.profiles.W F.data.h (chart W.controls.radius p) = OutgoingHistories.W F.data F.amp p := by
  have hf := ActivationStocks.profile_massFlux W.profiles F.data.h (W.domain_contains (chart_positive W.controls.radius_pos p).le heta)
  rw [((log_histories W hp.le heta).1), ((log_history_parameters W hp heta).1)] at hf
  unfold OutgoingHistories.W OutgoingHistories.X
  apply (eq_div_iff (exp_ne_zero p.1)).2
  apply mul_left_cancel₀ W.controls.radius_pos.ne'
  convert! hf using 1 <;>
    dsimp [chart, ActivationStocks.massFlux, OutgoingHistories.XW, OutgoingHistories.X,
      NaturalAxisData.D, NaturalAxisData.d, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor] <;> ring

theorem log_lags {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    W.profiles.angularLag F.data.h (chart W.controls.radius p) =
        HeatSwitchCone.Qs F W.controls.radius W.heat.coefficients p ∧
    W.profiles.axialLag F.data.h (chart W.controls.radius p) =
        HeatSwitchCone.Ns F W.controls.radius W.heat.coefficients p := by
  have hx := chart_positive W.controls.radius_pos p
  have hA := W.domain_contains hx.le heta
  have hf := f_positive W hx heta
  have hv := log_histories W hp.le heta
  have hd := log_history_parameters W hp heta
  have he := log_fields W hp heta
  constructor
  · rw [W.profiles.angularLag_integrated F.data.h hA hx.ne' (W.profiles.H_ne_zero hx.ne' hf.ne'),
      log_transport W hp heta, hv.2.1, hv.2.2.1, hd.2.1, hd.2.2.1, he.2.2]
    unfold HeatSwitchCone.Qs
    simp only [chart]
    rw [show 3 * p.1 / 2 = p.1 + p.1 / 2 by ring, exp_add]
    congr 1
    exact (fun {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0)
      (a b c k I Ieta J Jeta x z e : ℝ) ↦ show (a * (R * r * I) - b * (R * r * Ieta) - c * (R * r * Jeta) + k * (R * r * J)) /
          (R * x * (r * z * e)) =
        (a * I - b * Ieta - c * Jeta + k * J) / (x * z * e) by
        rw [show a * (R * r * I) - b * (R * r * Ieta) - c * (R * r * Jeta) + k * (R * r * J) =
          (R * r) * (a * I - b * Ieta - c * Jeta + k * J) by ring,
          show R * x * (r * z * e) = (R * r) * (x * z * e) by ring,
          mul_div_mul_left _ _ (mul_ne_zero hR hr)]) W.controls.radius_pos.ne' ((sqrt_pos.2 (mul_pos (by norm_num) W.controls.radius_pos)).ne' : sqrt (2 * W.controls.radius) ≠ 0) _ _ _ _ _ _ _ _ _ _ _
  · rw [W.profiles.axialLag_integrated F.data.h hA hx, log_transport W hp heta,
      he.1, hv.1, hv.2.2.2, hd.1, hd.2.2.2.1, hd.2.2.2.2, log_pressure W hp heta]
    unfold HeatSwitchCone.Ns
    simp only [chart]
    rw [(fun {R : ℝ} (hR : R ≠ 0) (a eta u v x : ℝ) ↦ show a * (R * u - eta * (R * v)) / (R * x) = a * (u - eta * v) / x by
        rw [show a * (R * u - eta * (R * v)) = R * (a * (u - eta * v)) by ring,
          mul_div_mul_left _ _ hR]) W.controls.radius_pos.ne',
      (fun {R : ℝ} (hR : R ≠ 0) (a b u v x : ℝ) ↦ show (a * (R * u) - b * (R * v)) / (R * x) = (a * u - b * v) / x by
          rw [show a * (R * u) - b * (R * v) = R * (a * u - b * v) by ring,
            mul_div_mul_left _ _ hR]) W.controls.radius_pos.ne']

theorem log_stocks {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    ReferenceBounds.p1 W.profiles F.data.h (chart W.controls.radius p) =
        HeatSwitchCone.stressScale F W.controls.radius W.heat.coefficients p ∧
    ReferenceBounds.p2 W.profiles F.data.h (chart W.controls.radius p) =
        W.controls.radius * exp p.1 * HeatSwitchCone.Ns F W.controls.radius W.heat.coefficients p /
          (NaturalAxisData.L F.data.h p.2 * HeatSwitchCone.logE F W.controls.radius W.heat.coefficients p) := by
  have hh := log_lags W hp heta
  constructor
  · rw [ReferenceBounds.p1, hh.1]
    rfl
  · grind [ReferenceBounds.p2, ReferenceBounds.ns, (log_fields W hp heta).2.1, chart, log_fields]

/-- Both radial shears are derivatives of the actual fields. The signed
axial convention is explicitly the negative of the outgoing convention. -/
theorem log_shears {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    ActivationContinuation.shearA W.profiles (chart W.controls.radius p) =
        HeatSwitchCone.radialA F W.controls.radius W.heat.coefficients p ∧
    ActivationContinuation.shearB W.profiles (chart W.controls.radius p) =
        -HeatSwitchCone.radialB F W.controls.radius W.heat.coefficients p := by
  have hx := chart_positive W.controls.radius_pos p
  have hC := W.domain_contains hx.le heta
  have hB : ∀ᶠ y in 𝓝 p.1, W.controls.heatJoin < W.controls.radius * exp y :=
    (continuous_const.mul continuous_exp).continuousAt.eventually (Ioi_mem_nhds hp)
  have hA := (Real.hasDerivAt_exp p.1).const_mul W.controls.radius
  have heq : (fun y => HeatSwitchCone.logE F W.controls.radius W.heat.coefficients (y, p.2)) =ᶠ[𝓝 p.1]
      (fun y => (sqrt (2 * W.controls.radius) * exp (y / 2)) *
        W.profiles.f (W.controls.radius * exp y, p.2)) := by
    filter_upwards [hB] with y hy
    rw [← (log_fields W (p := (y, p.2)) hy heta).2.1]
    change sqrt (2 * (W.controls.radius * exp y)) *
      W.profiles.f (W.controls.radius * exp y, p.2) = _
    rw [sqrt_chart W.controls.radius_pos]
  constructor
  · rw [HeatSwitchCone.radialA, ((((((hasDerivAt_id p.1).div_const 2).exp).const_mul (sqrt (2 * W.controls.radius))).mul ((radialPartial_hasDerivAt W.domain W.profiles.f_smooth hC).comp p.1 hA)).congr_of_eventuallyEq heq).deriv, heq.eq_of_nhds]
    unfold ActivationContinuation.shearA
    simp only [chart, id_eq, comp_apply]
    exact shear_dilation_cancel ((sqrt_pos.2 (mul_pos (by norm_num) W.controls.radius_pos)).ne' : sqrt (2 * W.controls.radius) ≠ 0) (exp_ne_zero _) (f_positive W hx heta).ne' _ _
  · rw [HeatSwitchCone.radialB, OutgoingHistories.dY_eq_deriv F.logU_contDiff, (((radialPartial_hasDerivAt W.domain W.profiles.U_smooth hC).comp p.1 hA).congr_of_eventuallyEq (show (fun y => F.logU (y, p.2)) =ᶠ[𝓝 p.1]
      (fun y => W.profiles.U (W.controls.radius * exp y, p.2)) by
      filter_upwards [hB] with y hy
      exact (log_fields W (p := (y, p.2)) hy heta).1.symm)).deriv]
    unfold ActivationContinuation.shearB
    rw [(log_fields W hp heta).2.1]
    simp only [chart]
    ring

end Witness

theorem stock_ratio_identity (x q n L e : ℝ) (hq : q ≠ 0) :
    x * n / (L * e) = (x * q / L) * (n / (e * q)) := by grind

noncomputable def HeatRelaxedAt (F : Profile) (XR : ℝ) (coef : ℝ → HeatedOutgoing.Coeff)
    (p : Point) : Prop :=
  0 < HeatSwitchCone.Qs F XR coef p ∧ 0 < HeatSwitchCone.radialA F XR coef p ∧
    2 < HeatSwitchCone.normalP F XR coef p ∧
    HeatSwitchCone.normalV F XR coef p <
      ConeAlgebra.coneBound (HeatSwitchCone.normalP F XR coef p) (HeatSwitchCone.normalJ F XR coef p)

/-- The pressure cancellation and all preceding histories are retained
before the first compensation patch, for every parameter. -/
theorem heated_histories_before_patch F {R} (hR : 0 < R)
    (coef : ℝ → HeatedOutgoing.Coeff) {p : Point} (hp : p.1 ≤ OutgoingDilation.patchClock F) :
    HeatSwitchCone.logI F R coef p = OutgoingHistories.I F.reset p ∧
      HeatSwitchCone.logS F R coef p = OutgoingHistories.S F.reset F.amp p ∧
      HeatSwitchCone.logPi F R coef p = OutgoingHistories.Pi F.reset p := by
  have hA (t : ℝ) (ht : t ∈ uIcc (OutgoingDilation.patchClock F) p.1) :
      HeatSwitchCone.logE F R coef (t, p.2) = F.logE (t, p.2) :=
    HeatSwitchCone.logE_before_patch F hR coef (ht.2.trans (max_le le_rfl hp))
  simp [HeatSwitchCone.logI, HeatSwitchCone.logS, HeatSwitchCone.logPi, (show (∫ t in OutgoingDilation.patchClock F..p.1,
      exp (3 * t / 2) * (HeatSwitchCone.logE F R coef (t, p.2) - F.logE (t, p.2))) = 0 by
      calc
        _ = ∫ _t in OutgoingDilation.patchClock F..p.1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp
          rw [hA t ht, sub_self, mul_zero]
        _ = 0 := by simp), (show (∫ t in OutgoingDilation.patchClock F..p.1,
      exp t * (HeatSwitchCone.logE F R coef (t, p.2) ^ 2 - F.logE (t, p.2) ^ 2)) = 0 by
      calc
        _ = ∫ _t in OutgoingDilation.patchClock F..p.1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp
          rw [hA t ht, sub_self, mul_zero]
        _ = 0 := by simp), (show (∫ t in OutgoingDilation.patchClock F..p.1,
      HeatSwitchCone.logE F R coef (t, p.2) ^ 2 - F.logE (t, p.2) ^ 2) = 0 by
      calc
        _ = ∫ _t in OutgoingDilation.patchClock F..p.1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp
          rw [hA t ht, sub_self]
        _ = 0 := by simp),
    mul_zero, add_zero, sub_zero, and_self]

theorem heated_lags_before_patch F {R} (hR : 0 < R)
    (coef : ℝ → HeatedOutgoing.Coeff) {p : Point} (hp : p.1 ≤ OutgoingDilation.patchClock F)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    HeatSwitchCone.Qs F R coef p = OutgoingHistories.Qs F.reset F.amp p ∧
      HeatSwitchCone.Ns F R coef p = OutgoingHistories.Ns F.reset F.amp p := by
  have hv := heated_histories_before_patch F hR coef hp
  constructor
  · rw [HeatSwitchCone.Qs, OutgoingHistories.Qs_integrated, hv.1, (funext (fun eta => (heated_histories_before_patch F hR coef (p := (p.1, eta)) hp).1) : (fun eta => HeatSwitchCone.logI F R coef (p.1, eta)) =
      (fun eta => OutgoingHistories.I F.reset (p.1, eta))),
      smooth_parameterWithin_eq_dEta (OutgoingHistories.I_smooth F.reset) heta,
      HeatSwitchCone.logE_before_patch F hR coef hp,
      show OutgoingHistories.X p * OutgoingHistories.H F.reset p =
        exp (3 * p.1 / 2) * F.logE p from OutgoingHistories.angularWeight_eq F.reset p]
  · rw [HeatSwitchCone.Ns, OutgoingHistories.Ns_integrated, hv.2.1, hv.2.2, (funext (fun eta => (heated_histories_before_patch F hR coef (p := (p.1, eta)) hp).2.1) : (fun eta => HeatSwitchCone.logS F R coef (p.1, eta)) =
      (fun eta => OutgoingHistories.S F.reset F.amp (p.1, eta))), (funext (fun eta => (heated_histories_before_patch F hR coef (p := (p.1, eta)) hp).2.2) : (fun eta => HeatSwitchCone.logPi F R coef (p.1, eta)) =
      (fun eta => OutgoingHistories.Pi F.reset (p.1, eta))),
      smooth_parameterWithin_eq_dEta (OutgoingHistories.S_smooth F.reset F.amp_contDiff) heta,
      smooth_parameterWithin_eq_dEta (OutgoingHistories.Pi_smooth F.reset) heta]
    rfl

namespace Witness
open scoped Topology ContDiff

variable {F : Profile} (W : NominalProfile.Witness F)

theorem log_second_stock {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hq : HeatSwitchCone.Qs F W.controls.radius W.heat.coefficients p ≠ 0) :
    ReferenceBounds.p2 W.profiles F.data.h (chart W.controls.radius p) =
      HeatSwitchCone.stressScale F W.controls.radius W.heat.coefficients p *
        HeatSwitchCone.ratio F W.controls.radius W.heat.coefficients p := by
  rw [(log_stocks W hp heta).2]
  exact stock_ratio_identity _ _ _ _ _ hq

theorem heat_relaxed {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hc : HeatRelaxedAt F W.controls.radius W.heat.coefficients p) :
    ActivationContinuation.IsRelaxed W.profiles F.data.h (chart W.controls.radius p) := by
  have hs := log_shears W hp heta
  unfold ActivationContinuation.IsRelaxed
  rw [hs.1, hs.2, (log_stocks W hp heta).1, log_second_stock W hp heta hc.1.ne']
  exact (fun {a b s r : ℝ} (ha : 0 < a)
      (hp : 2 < s * (1 - b * r / a))
      (hc : a * (1 + (b / a) ^ 2) <
        ConeAlgebra.coneBound (s * (1 - b * r / a)) (s * (r + b / a))) ↦ show ActivationContinuation.Relaxed a (-b) s (s * r) by
      have hP : ActivationContinuation.projection s (s * r) a (-b) = s * (1 - b * r / a) := by
        unfold ActivationContinuation.projection
        ring
      exact ⟨ha, hP ▸ hp, by rwa [(show ActivationContinuation.shearSize a (-b) = a * (1 + (b / a) ^ 2) by simp [ActivationContinuation.shearSize, neg_div, neg_sq]), hP, (show ActivationContinuation.transverse s (s * r) a (-b) = s * (r + b / a) by
          unfold ActivationContinuation.transverse
          ring)]⟩) hc.2.1 hc.2.2.1 hc.2.2.2

theorem heat_true {p} (hp : W.controls.heatJoin < (chart W.controls.radius p).1)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hc : HeatSwitchCone.TrueAt F W.controls.radius W.heat.coefficients p) :
    IsTrue W.profiles F.data.h (chart W.controls.radius p) := by
  refine ⟨heat_relaxed W hp heta ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2⟩, ?_⟩
  rw [(log_shears W hp heta).1, (log_shears W hp heta).2]
  simp [ActivationContinuation.shearSize, neg_div, neg_sq]
  exact hc.2.2.1

theorem chart_after_match {p} (hp : 0 ≤ p.1) :
    W.controls.heatJoin < (chart W.controls.radius p).1 := W.controls.heatJoin_lt_radius.trans_le
    (le_mul_of_one_le_right W.controls.radius_pos.le (Real.one_le_exp hp))

theorem clean_relaxed_before_hold
    (hc : OutgoingCone.ProfileCleanCone F W.controls.radius (-5)) {p}
    (hy : (-5 : ℝ) < p.1) (hhold : p.1 ≤ F.data.core.holdStart)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    ActivationContinuation.IsRelaxed W.profiles F.data.h (chart W.controls.radius p) := by
  exact heat_relaxed W ((fun {p : Point} hp ↦ (mul_lt_mul_of_pos_left (exp_lt_exp.2 hp) W.controls.radius_pos : W.controls.heatJoin < (chart W.controls.radius p).1)) hy) heta
    ((fun F {R : ℝ} (hR : 0 < R)
      coef {p : Point} (hp : p.1 < OutgoingDilation.patchClock F)
      (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
      (hc : OutgoingCone.RelaxedAt F.reset F.amp R p) ↦ show HeatRelaxedAt F R coef p by
        have hl := heated_lags_before_patch F hR coef hp.le heta
        have ha : HeatSwitchCone.radialA F R coef p = OutgoingEntranceCone.coneA F.reset p ∧
      HeatSwitchCone.radialB F R coef p = OutgoingEntranceCone.coneB F.reset F.amp p := by
          constructor
          · rw [HeatSwitchCone.radialA, (show (fun y => HeatSwitchCone.logE F R coef (y, p.2)) =ᶠ[𝓝 p.1]
              (fun y => F.logE (y, p.2)) by
              filter_upwards [Iio_mem_nhds hp] with y hy
              exact HeatSwitchCone.logE_before_patch F hR coef hy.le).deriv_eq, HeatSwitchCone.logE_before_patch F hR coef hp.le,
              OutgoingEntranceCone.coneA_eq_E_derivative,
              OutgoingHistories.dY_eq_deriv (OutgoingHistories.E_smooth F.reset)]
            rfl
          · rw [HeatSwitchCone.radialB, HeatSwitchCone.logE_before_patch F hR coef hp.le]
            rfl
        have hr : HeatSwitchCone.ratio F R coef p = OutgoingEntranceCone.coneRatio F.reset F.amp p := by
          simp [HeatSwitchCone.ratio, hl.1, hl.2, HeatSwitchCone.logE_before_patch F hR coef hp.le]
          rfl
        have hs : HeatSwitchCone.stressScale F R coef p = OutgoingHistories.p1 R F.reset F.amp p := by
          rw [HeatSwitchCone.stressScale, hl.1]
          rfl
        refine ⟨hl.1 ▸ hc.angular_positive, ha.1 ▸ hc.radial_positive, ?_, ?_⟩
        · simp [HeatSwitchCone.normalP, HeatSwitchCone.sourceC, hs, ha.1, ha.2, hr]
          exact hc.stress_gt_two
        · simp [HeatSwitchCone.normalP, HeatSwitchCone.normalJ, HeatSwitchCone.normalV,
            HeatSwitchCone.sourceC, HeatSwitchCone.sourceJ, hs, ha.1, ha.2, hr]
          exact hc.root_strict) F W.controls.radius_pos W.heat.coefficients
      (hhold.trans_lt (OutgoingDilation.patchClock_after_hold F)) heta
      (hc.relaxed p ⟨⟨hy.le, hhold.trans ((OutgoingTail.coreEndpoint_ge_hold F.data).trans
          (TerminalHistoryBridge.terminalStart_after_endpoint F).le : F.data.core.holdStart ≤ OutgoingCone.cleanEnd F.data)⟩, heta⟩))

theorem terminal_true {y eta} (hsmall : TerminalCone.SmallTail F.data)
    (hXR : TerminalCone.radiusThreshold F ≤ W.controls.radius)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hy' : y < OutgoingTail.tailEnd F.data)
    (heta : eta ∈ HeatedOutgoing.parameterDomain) :
    IsTrue W.profiles F.data.h (chart W.controls.radius (y, eta)) := heat_true W (chart_after_match W ((SchedulePressure.endpoint_pos F.data).le.trans
      ((TerminalHistoryBridge.terminalStart_after_endpoint F).le.trans hy) : 0 ≤ y)) heta
    (TerminalHistoryBridge.terminal_forward_cone F W.outgoing_specification W.heat.physical
      hsmall hXR hy hy' heta).1

end Witness

/-! ## A compensation bound chosen before the entrance radius -/

structure CompensatedFamily (F : Profile) where
  bound : ℝ
  bound_pos : 0 < bound
  radiusFloor : ℝ
  radiusFloor_pos : 0 < radiusFloor
  branches : ∀ XR, radiusFloor ≤ XR → Nonempty (ExtendedHeatedOutgoing.Witness F XR bound)
  true_from_hold : ∀ XR, radiusFloor ≤ XR →
    ∀ w : ExtendedHeatedOutgoing.Witness F XR bound,
    ∀ p ∈ OutgoingCone.trueWindow F.data, HeatSwitchCone.TrueAt F XR w.coefficients p

namespace CompensatedFamily
open scoped Topology ContDiff

variable {F : Profile} (G : CompensatedFamily F)

/-- The actual heat witness and the nominal fields are constructed only after
the same physical radius has met the previously fixed bound. -/
noncomputable def assemble {D : ℝ} (hF : Specification F D)
    (A : AxisStage F) (c : Controls A) (hr : G.radiusFloor ≤ c.radius)
    (hsep : c.separation ≤ exp (-8))
    (hs : ∀ eta ∈ HeatedOutgoing.parameterDomain, SmallDebt F c.debt eta) : NominalProfile.Witness F :=
  ⟨A, c, D, hF, G.bound, Classical.choice (G.branches c.radius hr), hsep, hs⟩

theorem assemble_true_from_hold {D} (hF : Specification F D)
    A (c : Controls A) hr
    hsep
    hs
    (p : Point) (hp : p ∈ OutgoingCone.trueWindow F.data) :
    HeatSwitchCone.TrueAt F c.radius (G.assemble hF A c hr hsep hs).heat.coefficients p :=
  G.true_from_hold c.radius hr _ p hp

theorem assemble_profile_true {D} (hF : Specification F D)
    A (c : Controls A) hr
    hsep
    hs
    (p : Point) (hp : p ∈ OutgoingCone.trueWindow F.data) :
    IsTrue (G.assemble hF A c hr hsep hs).profiles F.data.h (chart c.radius p) := by
  let W := G.assemble hF A c hr hsep hs
  exact Witness.heat_true W (Witness.chart_after_match W (F.data.core.holdStart_pos.le.trans hp.1.1 : 0 ≤ p.1)) hp.2
    (G.assemble_true_from_hold hF A c hr hsep hs p hp)

theorem assemble_profile_true_late {D} (hF : Specification F D)
    A (c : Controls A) hr
    hsep
    hs
    (hsmall : TerminalCone.SmallTail F.data) (hXR : TerminalCone.radiusThreshold F ≤ c.radius)
    {p} (hp : F.data.core.holdStart ≤ p.1) (hend : p.1 < OutgoingTail.tailEnd F.data)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    IsTrue (G.assemble hF A c hr hsep hs).profiles F.data.h (chart c.radius p) := by
  by_cases hy : p.1 ≤ OutgoingCone.cleanEnd F.data
  · exact G.assemble_profile_true hF A c hr hsep hs p ⟨⟨hp, hy⟩, heta⟩
  · exact Witness.terminal_true (G.assemble hF A c hr hsep hs) hsmall hXR
      (le_of_not_ge hy) hend heta

theorem assemble_profile_relaxed_outer {D} (hF : Specification F D)
    A (c : Controls A) hr
    hsep
    hs
    (hsmall : TerminalCone.SmallTail F.data) (hXR : TerminalCone.radiusThreshold F ≤ c.radius)
    (hclean : OutgoingCone.ProfileCleanCone F c.radius (-5))
    {p} (hp : (-5 : ℝ) < p.1) (hend : p.1 < OutgoingTail.tailEnd F.data)
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    ActivationContinuation.IsRelaxed (G.assemble hF A c hr hsep hs).profiles F.data.h
      (chart c.radius p) := by
  by_cases hy : p.1 ≤ F.data.core.holdStart
  · exact Witness.clean_relaxed_before_hold (G.assemble hF A c hr hsep hs) hclean hp hy heta
  · exact (G.assemble_profile_true_late hF A c hr hsep hs hsmall hXR (le_of_not_ge hy) hend heta).1

/-- The already selected axis stage and continuation are used literally in
the final fields; only the compensation branch is selected here. -/
noncomputable def assemblePrepared {D : ℝ} (hF : Specification F D)
    {N : ℕ} {delta radiusFloor : ℝ}
    (M : MatchingConeBounds.PreparedWitness F N delta radiusFloor)
    (hr : G.radiusFloor ≤ radiusFloor) : NominalProfile.Witness F :=
  G.assemble hF M.axis M.controls (hr.trans M.bounds.radius_large)
    M.bounds.matching.separation.le (fun _eta heta => M.bounds.matching.smallDebt M.bounds.debt_radius heta)

theorem prepared_continuation_relaxed {D} (hF : Specification F D)
    {N} {delta radiusFloor}
    (M : MatchingConeBounds.PreparedWitness F N delta radiusFloor)
    hr {p}
    (heta : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hp : p.1 ∈ Icc M.continuation.parameters.startRadius (110 : ℝ)) :
    ActivationContinuation.IsRelaxed (G.assemblePrepared hF M hr).profiles F.data.h p :=
  Witness.continuation_relaxed (G.assemblePrepared hF M hr) M.continuation M.shapeTime_pos rfl heta hp

theorem prepared_shape_relaxed {D} (hF : Specification F D)
    {N} {delta radiusFloor}
    (M : MatchingConeBounds.PreparedWitness F N delta radiusFloor)
    hr {X eta}
    (hX : NominalProfile.Xi ≤ X) (hR : X ≤ M.controls.radius * exp (-8))
    (heta : eta ∈ HeatedOutgoing.parameterDomain) :
    ActivationContinuation.IsRelaxed (G.assemblePrepared hF M hr).profiles F.data.h (X, eta) := by
  let W := G.assemblePrepared hF M hr
  have hsmall := M.bounds.matching.smallDebt M.bounds.debt_radius heta
  apply Witness.prefix_relaxed W (NominalProfile.Xi_pos.trans_le hX) _ heta (M.bounds.shape_relaxed hX hR heta ((fun {F : Profile} {A : AxisStage F} {N : ℕ} {eps T : ℝ}
        (w : ActivationContinuation.ContinuationWitness A.natural A.scale_pos A.small
          F.axisDatum_contDiff N eps) hT
        hsep {eta : ℝ}
        (hsmall : SmallDebt F (Controls.ofContinuation A w T hT).debt eta)
        (heta : eta ∈ HeatedOutgoing.parameterDomain) ↦ show 2 < ReferenceBounds.p1 ((Controls.ofContinuation A w T hT).profiles hsep)
          F.data.h (NominalProfile.Xi, eta) by
        rw [((fun {F : Profile} {A : AxisStage F} (c : Controls A)
            hsep {p : Point}
            (hsmall : SmallDebt F c.debt p.2) (hX : 0 < p.1) (hXi : p.1 ≤ NominalProfile.Xi)
            (heta : p.2 ∈ HeatedOutgoing.parameterDomain) ↦ show ActivationContinuation.shearA (c.profiles hsep) p = ActivationContinuation.shearA c.seedProfiles p ∧
              ActivationContinuation.shearB (c.profiles hsep) p = ActivationContinuation.shearB c.seedProfiles p ∧
              ReferenceBounds.p1 (c.profiles hsep) F.data.h p = ReferenceBounds.p1 c.seedProfiles F.data.h p ∧
              ReferenceBounds.p2 (c.profiles hsep) F.data.h p = ReferenceBounds.p2 c.seedProfiles F.data.h p by
            apply coordinates_of_prefix (c.profiles hsep) c.seedProfiles F.data.h isOpen_univ rfl
              (fun q _ hq => c.f_before_Xi hq) (fun q _ hq => (c.physical_before_Xi hsep hq).1)
              (c.admissible_nonnegative hX.le (NominalProfile.physical_band_in_parameterInterval heta) hsmall)
              _ hX hXi (mem_univ _)
            · exact (c.seedF_positive (NominalProfile.physical_band_in_parameterInterval heta) hX.le).ne'
            · exact ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg A.scale_pos.le hX.le),
                NominalProfile.physical_band_in_parameterInterval heta⟩) (Controls.ofContinuation A w T hT) hsep (p := (NominalProfile.Xi, eta)) hsmall
          NominalProfile.Xi_pos le_rfl heta).2.2.1]
        exact w.final_first 110 ⟨w.parameters.hold_lt_final.le, le_rfl⟩ eta heta) M.continuation M.shapeTime_pos
      M.bounds.matching.separation.le hsmall heta))
  exact hR.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.2 (by norm_num : (-8 : ℝ) ≤ -5)) M.controls.radius_pos.le)

end CompensatedFamily

namespace Initial
open scoped Topology ContDiff

open NaturalAxisCoefficients

/-- Exact physical shears on the initial natural collar. -/
theorem physical_initial_shears {h j σ Λ C} {P0} {d : AnalyticInputs h j σ P0}
    (E : NaturalEntrance.EntranceProfile d Λ C) {hΛ}
    {hsmall} {hP0}
    (r : ActivationContinuation.RampParameters E.profile.family hΛ hsmall hP0)
    {y η} (hy : y ≤ r.refTime) (hη : η ∈ ReferencePath.parameterInterval) :
    let N := ReferencePath.Input.ofNatural hΛ E.profile.family
    let L := FromReference.refLog N r.refTime
    let U := FromReference.refAxial N r.refTime
    let z : Point := (radius N.endpoint y, η)
    ActivationContinuation.shearA r.profiles z = actualP1 r.actTime r.kappa L (y, η) ∧
      ActivationContinuation.shearB r.profiles z = actualP2 r.actTime r.kappa N.endpoint L U (y, η) := by
  let N := ReferencePath.Input.ofNatural hΛ E.profile.family
  let L := FromReference.refLog N r.refTime
  let U := FromReference.refAxial N r.refTime
  let z : Point := (radius N.endpoint y, η)
  let R := r.reference
  let P := r.profiles
  have hx : 0 < z.1 := mul_pos N.endpoint_pos (exp_pos y)
  have hd := TransitionRamp.physical_radial_equations E.profile.family hΛ hsmall
    r.refTime_pos r.refTime_bound hP0 (κ := r.kappa) r.actTime_pos r.before_big
      r.widthU_pos r.widthA_pos hη hx
  change (z.1 * radialPartial P.f z / P.f z =
      TransitionRamp.angularSlope r.actTime r.kappa R.bigTime r.widthU r.widthA R.angularStock (R.logPoint z)) ∧
    (z.1 * radialPartial P.U z =
      TransitionRamp.axialSlope r.actTime r.kappa R.bigTime r.widthU R.axialStock (R.logPoint z)) at hd
  rw [(show R.logPoint z = (y, η) by
      change (R.logTime (radius R.radius0 y), η) = (y, η)
      rw [R.logTime_chart])] at hd
  have hs := TransitionRamp.ofNatural_stock_slopes E.profile.family hΛ hsmall
    r.refTime_pos r.refTime_bound hP0 y hy hη
  change R.angularStock (y, η) = -2 * radialPartial L (y, η) ∧
    R.axialStock (y, η) = -2 * radialPartial U (y, η) at hs
  have hb : y ≤ R.bigTime := hy.trans r.before_big
  have hb' : y ≤ R.bigTime + r.widthU := by linarith [r.widthU_pos]
  have hR : z.1 ≤ N.endpoint * exp r.refTime :=
    mul_le_mul_of_nonneg_left (exp_le_exp.2 hy) N.endpoint_pos.le
  constructor
  · change ActivationContinuation.shearA P z = _
    calc
      _ = -2 * (z.1 * radialPartial P.f z / P.f z) := by unfold ActivationContinuation.shearA; ring
      _ = -2 * TransitionRamp.baseSlope r.actTime r.kappa R.angularStock (y, η) := by
        rw [hd.1, TransitionRamp.angularSlope_before r.widthA_pos R.angularStock hb']
      _ = damping r.actTime r.kappa y * referenceP1 L (y, η) := by
        unfold TransitionRamp.baseSlope
        rw [hs.1]
        unfold referenceP1
        ring
      _ = _ := (actualP1_eq r.actTime r.kappa ReferencePath.parameterInterval_open (FromReference.refLog_smooth N r.refTime_pos r.refTime_bound) y hη).symm
  · change ActivationContinuation.shearB P z = _
    calc
      _ = -2 * (z.1 * radialPartial P.U z) / P.E z := by unfold ActivationContinuation.shearB; ring
      _ = -2 * TransitionRamp.baseSlope r.actTime r.kappa R.axialStock (y, η) /
          velocity N.endpoint (activatedAngular r.actTime r.kappa L) (y, η) := by
        rw [hd.2, TransitionRamp.axialSlope_before r.widthU_pos R.axialStock hb, (show P.E z = velocity N.endpoint (activatedAngular r.actTime r.kappa L) (y, η) by
            change sqrt (2 * z.1) * P.f z = _
            rw [((r.initial_fields hη hR).1.trans
                (FromReference.f_logPullback N r.actTime_pos r.refTime_pos r.refTime_bound r.kappa y hη) : P.f z = activatedAngular r.actTime r.kappa L (y, η))]
            rfl)]
      _ = -2 * (damping r.actTime r.kappa y * radialPartial U (y, η)) /
          velocity N.endpoint (activatedAngular r.actTime r.kappa L) (y, η) := by
        unfold TransitionRamp.baseSlope
        rw [hs.2]
        ring
      _ = _ := by
        unfold actualP2
        rw [(controlled_hasDerivAt r.actTime r.kappa ReferencePath.parameterInterval_open (FromReference.refAxial_smooth N r.refTime_pos r.refTime_bound) y hη).deriv]

/-- Positivity from this same constructed entrance profile. -/
theorem referenceP1_positive_initial {h j σ Λ C} {P0} {d : AnalyticInputs h j σ P0}
    (E : NaturalEntrance.EntranceProfile d Λ C) {hΛ}
    {hsmall} {hP0}
    (r : ActivationContinuation.RampParameters E.profile.family hΛ hsmall hP0)
    {y η} (hy : y ≤ r.refTime) (hη : η ∈ Icc (-1 : ℝ) 1) :
    0 < referenceP1 (FromReference.refLog
      (ReferencePath.Input.ofNatural hΛ E.profile.family) r.refTime) (y, η) := by
  let N := ReferencePath.Input.ofNatural hΛ E.profile.family
  rw [ActivationCone.referenceP1_natural N r.refTime_pos r.refTime_bound hy (original_interval_interior hη)]
  apply E.slope_positive
  · change (Λ * (N.fromLog (y, η)).1, η) ∈ NaturalEntrance.entranceSet
    have he : exp y < 41 / 40 := by grind [ReferencePath.rampLimit, exp_log, exp_lt_exp, r.refTime_pos, r.refTime_bound]
    have hid : Λ * (N.fromLog (y, η)).1 = 4 * exp y := N.fromLog_scaled (y, η)
    exact ⟨⟨by rw [hid]; positivity, by rw [hid]; linarith⟩, hη⟩
  · exact mul_pos N.endpoint_pos (exp_pos y)

theorem shearSize_eq_initial a b (ha : a ≠ 0) :
    ActivationContinuation.shearSize a b = a + b ^ 2 / a := by
  unfold ActivationContinuation.shearSize
  field_simp

/-- The actual ACT histories of the same continuation witness give the
logarithmic stock coordinates in its initial activation certificate. -/
theorem physical_initial_stocks {h j σ Λ C} {P0}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    {hΛ} {hsmall}
    {hP0}
    (r : ActivationContinuation.RampParameters E.profile.family hΛ hsmall hP0)
    {y η} (hy : y ≤ r.refTime) (hη : η ∈ ReferencePath.parameterInterval) :
    let N := ReferencePath.Input.ofNatural hΛ E.profile.family
    let L := FromReference.refLog N r.refTime
    let U := FromReference.refAxial N r.refTime
    let I := ActivationStocks.FromReference.initial N r.refTime_pos r.refTime_bound P0 hP0
    let z : Point := (radius N.endpoint y, η)
    ReferenceBounds.p1 r.profiles h z =
      ActivationCone.activatedStockOne h N.endpoint I L U r.actTime r.kappa (y, η) ∧
    ReferenceBounds.p2 r.profiles h z =
      ActivationCone.activatedStockTwo h N.endpoint I L U r.actTime r.kappa (y, η) := by
  let N := ReferencePath.Input.ofNatural hΛ E.profile.family
  let z : Point := (radius N.endpoint y, η)
  let Q := FromReference.histories N r.actTime_pos r.refTime_pos
    r.refTime_bound r.kappa P0 hP0
  have hz : z ∈ N.radialDomain.carrier := FromReference.log_radius_mem N y hη
  have hX : 0 < z.1 := mul_pos N.endpoint_pos (exp_pos y)
  have hc := coordinates_of_prefix r.profiles Q h
    ReferencePath.parameterInterval_open (R := N.endpoint * exp r.refTime) rfl
    (fun p hp hpR => (r.initial_fields hp hpR).1)
    (fun p hp hpR => (r.initial_fields hp hpR).2)
    (p := z) hz hz hX (mul_le_mul_of_nonneg_left (exp_le_exp.2 hy) N.endpoint_pos.le : z.1 ≤ N.endpoint * exp r.refTime) hη ((FromReference.f_pos N r.actTime r.kappa r.refTime hz hX.le).ne' : Q.f z ≠ 0)
  refine ⟨hc.2.2.1.trans ?_, hc.2.2.2.trans ?_⟩
  · exact (p1_eq_stock Q h z).trans (ActivationStocks.FromReference.actual_stockOne_logView N r.actTime_pos
      r.refTime_pos r.refTime_bound r.kappa h P0 hP0 y hη)
  · exact (p2_eq_stock Q h z).trans (ActivationStocks.FromReference.actual_stockTwo_logView N r.actTime_pos
      r.refTime_pos r.refTime_bound r.kappa h P0 hP0 y hη)


theorem activation_cone {h j σ Λ C} {P0}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    {hΛ} {hsmall}
    {hP0} {order} {eps}
    (w : ActivationContinuation.ContinuationWitness E hΛ hsmall hP0 order eps) :
    let N := ReferencePath.Input.ofNatural hΛ E.profile.family
    (∀ y eta, 0 < y → y ≤ w.parameters.actTime → eta ∈ Icc (-1 : ℝ) 1 →
      ActivationContinuation.IsRelaxed w.parameters.profiles h (radius N.endpoint y, eta)) ∧
    ∃ t, 0 < t ∧ t ≤ w.parameters.actTime ∧
      ∀ y eta, 0 < y → y ≤ t → eta ∈ Icc (-1 : ℝ) 1 →
        IsTrue w.parameters.profiles h (radius N.endpoint y, eta) := by
  let r := w.parameters
  let N := ReferencePath.Input.ofNatural hΛ E.profile.family
  let L := FromReference.refLog N r.refTime
  let U := FromReference.refAxial N r.refTime
  let I := ActivationStocks.FromReference.initial N r.refTime_pos r.refTime_bound P0 hP0
  obtain ⟨theta, hF, hH, hD⟩ := w.initial_activation
  have hB (y eta : ℝ) (hy : y ≤ r.actTime) (hA : eta ∈ Icc (-1 : ℝ) 1) :
      0 < actualP1 r.actTime r.kappa L (y, eta) := actualP1_pos r.actTime ⟨r.kappa_pos, r.kappa_lt_one.le⟩
      ReferencePath.parameterInterval_open
      (FromReference.refLog_smooth N r.refTime_pos r.refTime_bound) y
      (original_interval_interior hA) (referenceP1_positive_initial E r (hy.trans r.actTime_le) hA)
  have hE (y eta : ℝ) (hy : y ≤ r.actTime) (hA : eta ∈ Icc (-1 : ℝ) 1) :
      ActivationContinuation.shearSize
        (ActivationContinuation.shearA r.profiles (radius N.endpoint y, eta))
        (ActivationContinuation.shearB r.profiles (radius N.endpoint y, eta)) =
          shearSize r.actTime r.kappa N.endpoint L U (y, eta) := by
    have hs := physical_initial_shears E r (hy.trans r.actTime_le) (original_interval_interior hA)
    rw [hs.1, hs.2, shearSize_eq_initial _ _ (hB y eta hy hA).ne']
    rfl
  have hG (y eta : ℝ) (hy : y ≤ r.actTime) (hA : eta ∈ Icc (-1 : ℝ) 1) :
      ActivationContinuation.projection
        (ReferenceBounds.p1 r.profiles h (radius N.endpoint y, eta))
        (ReferenceBounds.p2 r.profiles h (radius N.endpoint y, eta))
        (ActivationContinuation.shearA r.profiles (radius N.endpoint y, eta))
        (ActivationContinuation.shearB r.profiles (radius N.endpoint y, eta)) =
          ActivationCone.activatedProjection h N.endpoint I L U r.actTime r.kappa (y, eta) := by
    have hs := physical_initial_shears E r (hy.trans r.actTime_le) (original_interval_interior hA)
    have hp := physical_initial_stocks E r (hy.trans r.actTime_le) (original_interval_interior hA)
    rw [hs.1, hs.2, hp.1, hp.2]
    rfl
  have hC (y eta : ℝ) (hy0 : 0 < y) (hy : y ≤ r.actTime) (hA : eta ∈ Icc (-1 : ℝ) 1) :
      ActivationContinuation.IsRelaxed r.profiles h (radius N.endpoint y, eta) := by
    have hc := hD y ⟨hy0, hy⟩ eta hA
    refine ⟨?_, ?_, ?_⟩
    · rw [(physical_initial_shears E r (hy.trans r.actTime_le) (original_interval_interior hA)).1]
      exact hB y eta hy hA
    · grind [lt_trans]
    · rw [hE y eta hy hA, hG y eta hy hA, (fun (y eta : ℝ) (hy : y ≤ r.actTime) (hA : eta ∈ Icc (-1 : ℝ) 1) ↦ show ActivationContinuation.transverse
            (ReferenceBounds.p1 r.profiles h (radius N.endpoint y, eta))
            (ReferenceBounds.p2 r.profiles h (radius N.endpoint y, eta))
            (ActivationContinuation.shearA r.profiles (radius N.endpoint y, eta))
            (ActivationContinuation.shearB r.profiles (radius N.endpoint y, eta)) =
              ActivationCone.activatedCross h N.endpoint I L U r.actTime r.kappa (y, eta) by
            have hs := physical_initial_shears E r (hy.trans r.actTime_le) (original_interval_interior hA)
            have hp := physical_initial_stocks E r (hy.trans r.actTime_le) (original_interval_interior hA)
            rw [hs.1, hs.2, hp.1, hp.2]
            rfl) y eta hy hA]
      exact hc.2.2.2.1
  refine ⟨hC, theta * r.actTime, mul_pos hF r.actTime_pos, ?_, ?_⟩
  · nlinarith only [r.actTime_pos, hF, hH, hD, hB, hE, hG, hC]
  · intro y eta hy0 hy hA
    have hyT : y ≤ r.actTime := hy.trans (by nlinarith [r.actTime_pos])
    refine ⟨hC y eta hy0 hyT hA, ?_⟩
    rw [hE y eta hyT hA]
    exact lt_trans (by norm_num : (2 : ℝ) < 2 + 1 / 16) ((hD y ⟨hy0, hyT⟩ eta hA).2.2.2.2 hy)

end Initial

/-! ## The active annulus and one common ordered choice -/

noncomputable def activeLeft {F : Profile} (W : NominalProfile.Witness F) : ℝ := 4 / W.axis.scale

noncomputable def activeRight {F : Profile} (W : NominalProfile.Witness F) : ℝ :=
  W.controls.radius * exp (OutgoingTail.tailEnd F.data)

theorem activeLeft_pos {F} (W : NominalProfile.Witness F) : 0 < activeLeft W :=
  div_pos (by norm_num) W.axis.scale_pos

theorem activeLeft_lt_Xi {F} (W : NominalProfile.Witness F) :
    activeLeft W < NominalProfile.Xi := by
  have he := one_lt_exp_iff.2 W.controls.referenceWidth_pos
  exact (show activeLeft W < activeLeft W * exp W.controls.referenceWidth by nlinarith [activeLeft_pos W]).trans_le W.controls.activation_collar_le_Xi

theorem chart_log {R} (hR : 0 < R) {p} (hp : 0 < p.1) :
    chart R (log (p.1 / R), p.2) = p := by
  apply Prod.ext
  · dsimp [chart]
    rw [exp_log (div_pos hp hR), mul_div_cancel₀ _ hR.ne']
  · rfl

theorem log_chart_lt {R X y} (hR : 0 < R) (hX : 0 < X)
    (hy : X < R * exp y) : log (X / R) < y := by
  simpa [log_exp] using log_lt_log (div_pos hX hR) ((div_lt_iff₀ hR).2 (by simpa [mul_comm] using hy) : X / R < exp y)

theorem lt_log_chart {R X y} (hR : 0 < R)
    (hy : R * exp y < X) : y < log (X / R) := by
  simpa [log_exp] using log_lt_log (exp_pos y) ((lt_div_iff₀ hR).2 (by simpa [mul_comm] using hy) : exp y < X / R)

/-- Every assertion concerns the same physical fields and absolute
histories. The extra lower speed condition is asserted only on the two
regions where the pre-modulation construction proves it. -/
structure Certificate {F : Profile} (W : NominalProfile.Witness F) : Prop where
  relaxed : ∀ p, activeLeft W < p.1 → p.1 < activeRight W →
    p.2 ∈ HeatedOutgoing.parameterDomain → ActivationContinuation.IsRelaxed W.profiles F.data.h p
  initial : ∃ t, 0 < t ∧ t ≤ W.controls.activationTime ∧
    ∀ y eta, 0 < y → y ≤ t → eta ∈ HeatedOutgoing.parameterDomain →
      IsTrue W.profiles F.data.h (chart (activeLeft W) (y, eta))
  outgoing : ∀ y eta, F.data.core.holdStart ≤ y → y < OutgoingTail.tailEnd F.data →
    eta ∈ HeatedOutgoing.parameterDomain → IsTrue W.profiles F.data.h (chart W.controls.radius (y, eta))

/-- Intermediate data retain the actual continuation and its repair
coefficients. The existence theorem below constructs every cone field in
this record from the already proved estimates. -/
structure Assembly (d : PreparedOutgoing.PreparedProfile) where
  family : CompensatedFamily d.profile
  delta : ℝ
  radiusFloor : ℝ
  matching : MatchingConeBounds.PreparedWitness d.profile 1 delta radiusFloor
  family_floor : family.radiusFloor ≤ radiusFloor
  terminal_floor : TerminalCone.radiusThreshold d.profile ≤ matching.controls.radius
  clean : OutgoingCone.ProfileCleanCone d.profile matching.controls.radius (-5)
  repair : ∀ p,
    p.1 ∈ Icc (matching.controls.radius * exp (-8)) (matching.controls.radius * exp (-5)) →
    p.2 ∈ HeatedOutgoing.parameterDomain →
    ActivationContinuation.IsRelaxed
      (matching.controls.profiles matching.bounds.matching.separation.le) d.profile.data.h p

namespace Assembly
open scoped Topology ContDiff

variable {d : PreparedOutgoing.PreparedProfile} (A : Assembly d)

noncomputable def witness : NominalProfile.Witness d.profile :=
  A.family.assemblePrepared d.specification A.matching A.family_floor

theorem outgoing {y eta} (hy : d.profile.data.core.holdStart ≤ y)
    (hend : y < OutgoingTail.tailEnd d.profile.data) (heta : eta ∈ HeatedOutgoing.parameterDomain) :
    IsTrue A.witness.profiles d.profile.data.h (chart A.witness.controls.radius (y, eta)) :=
  A.family.assemble_profile_true_late d.specification A.matching.axis A.matching.controls
    (A.family_floor.trans A.matching.bounds.radius_large) A.matching.bounds.matching.separation.le
    _ d.terminal A.terminal_floor hy hend heta

theorem outer_relaxed {p} (hXi : NominalProfile.Xi ≤ p.1)
    (hend : p.1 < activeRight A.witness) (heta : p.2 ∈ HeatedOutgoing.parameterDomain) :
    ActivationContinuation.IsRelaxed A.witness.profiles d.profile.data.h p := by
  have hx := NominalProfile.Xi_pos.trans_le hXi
  by_cases hB : p.1 ≤ A.matching.controls.radius * exp (-8)
  · exact A.family.prepared_shape_relaxed d.specification A.matching A.family_floor hXi hB heta
  by_cases hA : p.1 ≤ A.matching.controls.radius * exp (-5)
  · exact Witness.prefix_relaxed A.witness hx hA heta
      (A.repair p ⟨(lt_of_not_ge hB).le, hA⟩ heta)
  have hc := A.family.assemble_profile_relaxed_outer d.specification A.matching.axis A.matching.controls
    (A.family_floor.trans A.matching.bounds.radius_large) A.matching.bounds.matching.separation.le
    (fun _eta hη => A.matching.bounds.matching.smallDebt A.matching.bounds.debt_radius hη)
    d.terminal A.terminal_floor A.clean (p := (log (p.1 / A.matching.controls.radius), p.2)) (lt_log_chart A.matching.controls.radius_pos (lt_of_not_ge hA)) (log_chart_lt A.matching.controls.radius_pos hx hend) heta
  rwa [chart_log A.matching.controls.radius_pos hx] at hc

theorem initial_cones :
    (∀ y eta, 0 < y → y ≤ A.witness.controls.activationTime →
      eta ∈ HeatedOutgoing.parameterDomain →
      ActivationContinuation.IsRelaxed A.witness.profiles d.profile.data.h
        (chart (activeLeft A.witness) (y, eta))) ∧
    ∃ t, 0 < t ∧ t ≤ A.witness.controls.activationTime ∧
      ∀ y eta, 0 < y → y ≤ t → eta ∈ HeatedOutgoing.parameterDomain →
        IsTrue A.witness.profiles d.profile.data.h (chart (activeLeft A.witness) (y, eta)) := by
  have hb := Initial.activation_cone A.matching.axis.natural A.matching.continuation
  have hXi (y eta : ℝ) (hy : y ≤ A.witness.controls.activationTime) :
      (chart (activeLeft A.witness) (y, eta)).1 ≤ NominalProfile.Xi := (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (hy.trans A.witness.controls.activationTime_le))
      (activeLeft_pos A.witness).le).trans A.witness.controls.activation_collar_le_Xi
  constructor
  · intro y eta hy0 hy hA
    exact Witness.seed_relaxed A.witness (chart_positive (activeLeft_pos A.witness) (y, eta))
      (hXi y eta hy) hA (hb.1 y eta hy0 hy hA)
  · obtain ⟨t, ht, htT, hB⟩ := hb.2
    refine ⟨t, ht, htT, ?_⟩
    intro y eta hy0 hy hA
    exact Witness.seed_true A.witness (chart_positive (activeLeft_pos A.witness) (y, eta))
      (hXi y eta (hy.trans htT)) hA (hB y eta hy0 hy hA)

/-- The nominal profile has the relaxed cone throughout its active
annulus and the true cone in its initial collar and from the shaped hold
through the terminal region. Every component uses the stored witness. -/
theorem certificate : Certificate A.witness := by
  have hi := A.initial_cones
  refine ⟨?_, hi.2, ?_⟩
  · intro p hl hr hA
    have hx := (activeLeft_pos A.witness).trans hl
    by_cases hXi : p.1 ≤ NominalProfile.Xi
    · have hy0 : 0 < log (p.1 / activeLeft A.witness) := by
        apply lt_log_chart (activeLeft_pos A.witness)
        simpa [exp_zero, mul_one] using hl
      by_cases hy : log (p.1 / activeLeft A.witness) ≤ A.witness.controls.activationTime
      · grind [chart_log (activeLeft_pos A.witness) hx, chart_log]
      · have hB : A.matching.continuation.parameters.startRadius ≤ p.1 := by
          change activeLeft A.witness * exp A.witness.controls.activationTime ≤ p.1
          by_contra hn
          exact hy (log_chart_lt (activeLeft_pos A.witness) hx (lt_of_not_ge hn)).le
        exact A.family.prepared_continuation_relaxed d.specification A.matching A.family_floor
          hA ⟨hB, hXi⟩
    · exact A.outer_relaxed (le_of_not_ge hXi) hr hA
  · intro y eta hy hC hA
    exact A.outgoing hy hC hA

end Assembly

theorem exists_nominal_cone :
    ∃ (F : Profile) (W : NominalProfile.Witness F), Certificate W := by
  obtain ⟨d⟩ := PreparedOutgoing.exists_prepared
  obtain ⟨W, hW⟩ : ∃ W, Certificate W := by
    obtain ⟨A⟩ : Nonempty (Assembly d) := by
      obtain ⟨cleanFloor, hG, hD⟩ := d.clean (-5) (by norm_num)
      obtain ⟨G⟩ := (fun F {anchor left : ℝ}
          hc (ha : 0 < anchor) ↦ show Nonempty (CompensatedFamily F) by
          obtain ⟨R0, B, hR0, hB, hC⟩ := ExtendedHeatedOutgoing.exists_witness F
          obtain ⟨R1, _hR1, hH⟩ := HeatSwitchCone.preserves_true_cone F hc ha B
          exact ⟨⟨B, hB, max R0 R1, hR0.trans_le (le_max_left _ _),
            fun XR hXR => hC XR ((le_max_left _ _).trans hXR),
            fun XR hXR w p hp => hH XR ((le_max_right _ _).trans hXR) w.physical p hp⟩⟩) d.profile (hD (cleanFloor + 1) (by linarith)) (show 0 < cleanFloor + 1 by linarith)
      obtain ⟨delta, repairFloor, hF, _hrepairFloor, hE⟩ := RepairConeBounds.exists_repair_cone d.profile
      let floor := max G.radiusFloor (max (cleanFloor + 1) (max repairFloor (TerminalCone.radiusThreshold d.profile)))
      obtain ⟨M⟩ := MatchingConeBounds.preparedWitness_exists d.profile d.amplitude_lower d.height_upper
        1 le_rfl hF floor
      refine ⟨⟨G, delta, floor, M, (le_max_left _ _ : G.radiusFloor ≤ floor), ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)) : TerminalCone.radiusThreshold d.profile ≤ floor).trans M.bounds.radius_large,
        hD M.controls.radius ?_, ?_⟩⟩
      · have hh := ((le_max_left _ _).trans (le_max_right _ _) : cleanFloor + 1 ≤ floor).trans M.bounds.radius_large
        exact lt_of_lt_of_le (by linarith : cleanFloor < cleanFloor + 1) hh
      · intro p hp hA
        exact hE M.axis M.controls M.bounds.matching.separation.le (show JetBounds.FiniteJetBound 1 (RepairConeBounds.endpointError M.controls)
          (Icc (-1 : ℝ) 1) delta by
            intro n hn eta hA
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_abs]
            exact M.bounds.endpoint eta hA n hn) M.bounds.coefficients
          (((le_max_left _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)) : repairFloor ≤ floor).trans M.bounds.radius_large) p hp hA (M.bounds.matching.smallDebt M.bounds.debt_radius hA)
    exact ⟨A.witness, A.certificate⟩
  exact ⟨d.profile, W, hW⟩

end NavierStokes.NominalConeAssembly
