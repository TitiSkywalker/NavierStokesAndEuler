module

public import NavierStokes.HeatTailHistoryLimits
public import NavierStokes.HeatSwitchHistoryDerivatives
public import NavierStokes.TerminalCone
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
public import NavierStokes.HeatSwitchCone
public import NavierStokes.HeatedOutgoing
public import NavierStokes.LeadingStress
public import NavierStokes.TerminalEdgeFactor
open Real

@[expose] public section

/-!
# The same compensated histories and the terminal backward stress

All forward histories in this file use the supplied compensation witness.
The base outgoing energy identity is kept explicit; zero changes alone do
not imply a zero total energy moment.
-/

noncomputable section

namespace NavierStokes.TerminalHistoryBridge

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open OutgoingProfile (Profile)
open HeatedOutgoing (CompensationWitness Coeff)

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

noncomputable def angularHistory (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (η X : ℝ) : ℝ := ∫ u in Ioc 0 X, HeatedOutgoing.H F XR c (u,η)

noncomputable def energyHistory (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (η X : ℝ) : ℝ := ∫ u in Ioc 0 X, HeatedOutgoing.energyDensity F XR c η u

noncomputable def powerHistory (F : Profile) (XR X : ℝ) : ℝ :=
  ∫ u in Ioc 0 X, OutgoingDilation.powerH F XR u

theorem split_positive_integral {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {X} (hX : 0 ≤ X) :
    (∫ u in Ioc 0 X, f u) + (∫ u in Ioi X, f u) = ∫ u in Ioi 0, f u := by grind [Ioc_union_Ioi_eq_Ioi hX, Ioc_union_Ioi_eq_Ioi, setIntegral_union, Ioc_disjoint_Ioi_same, measurableSet_Ioi, hf.mono_set, Ioc_subset_Ioi_self, Ioi_subset_Ioi]

noncomputable def normalization (F : Profile) (XR : ℝ) : ℝ :=
  TerminalPressure.releasedNormalization F.data (OutgoingDilation.switchRadius F XR)

noncomputable def shift (F : Profile) (XR : ℝ) : ℝ :=
  log (OutgoingDilation.switchRadius F XR) - 1/5

noncomputable def physicalAngular (F : Profile) (XR : ℝ) (c : ℝ → Coeff) :
    SimilarityProfile.PhysicalProfile :=
  SimilarityProfile.pullback F.data.h (-TerminalPressure.amplitudeExponent F.data.h)
    (HeatedOutgoing.E F XR c)

noncomputable def physicalPressure (F : Profile) (XR : ℝ) (c : ℝ → Coeff) :
    SimilarityProfile.PhysicalProfile :=
  SimilarityProfile.pullback F.data.h (-2*TerminalPressure.amplitudeExponent F.data.h)
    (HeatedOutgoing.Pi F XR c)

theorem physicalAngular_eq_terminal F {XR} (hXR : 0 < XR)
    c {p}
    (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1/2 ≤ log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR) + 1/5) :
    physicalAngular F XR c p =
      TerminalStress.physicalHeat (normalization F XR) (1+F.data.h) p *
        TerminalPressure.outgoingTaper F.data (shift F XR) (log (SimilarityProfile.X F.data.h p)) := by
  have hK := OutgoingDilation.switchRadius_pos F XR hXR
  have hX := div_pos hs (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht)
  unfold physicalAngular SimilarityProfile.pullback SimilarityProfile.inner
  rw [HeatedOutgoing.E_after_switch F XR c (SimilarityProfile.eta F.data.h p)
    (SimilarityProfile.X F.data.h p) hXR (HeatedOutgoing.full_switch_above_radius hK hX hfull)]
  exact TerminalPressure.physicalEdit_eq_released_carrier F.data hK ht hs hfull

theorem full_switch_radial {F} {XR} (hXR : 0 < XR)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1/2 ≤ log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR) + 1/5) {u} (hu : p.2.1 ≤ u) :
    1/2 ≤ log (SimilarityProfile.X F.data.h (p.1,(u,p.2.2)) /
      OutgoingDilation.switchRadius F XR) + 1/5 := by
  have hq := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have hK := OutgoingDilation.switchRadius_pos F XR hXR
  have hX : 0 < SimilarityProfile.X F.data.h p := div_pos hs hq
  have hA := log_le_log (div_pos hX hK) (div_le_div_of_nonneg_right (show SimilarityProfile.X F.data.h p ≤ SimilarityProfile.X F.data.h (p.1,(u,p.2.2)) by
      change p.2.1 / SimilarityProfile.q F.data.h p ≤ u / SimilarityProfile.q F.data.h p
      exact div_le_div_of_nonneg_right hu hq.le) hK.le)
  linarith

/-! ## The actual forward stress on the switched tail -/

noncomputable def forwardTheta (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (p : ℝ × ℝ) : ℝ :=
  HeatSwitchCone.logE F XR c p / sqrt (2 * XR * exp p.1) *
    (XR * exp p.1 * HeatSwitchCone.Qs F XR c p /
      CoordinateAlgebra.L F.data.h p.2 - HeatSwitchCone.radialA F XR c p)

noncomputable def forwardAxial (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (p : ℝ × ℝ) : ℝ :=
  XR * exp p.1 * HeatSwitchCone.Ns F XR c p /
    (CoordinateAlgebra.L F.data.h p.2 * sqrt (2 * XR * exp p.1))

theorem terminalStart_after_endpoint (F : Profile) :
    F.data.core.endpoint < TerminalCone.terminalStart F.data := by grind [TerminalCone.terminalStart, OutgoingTail.releaseStart_gt_flattenEnd, OutgoingTail.tailStart_gt_release, OutgoingTail.flattenEnd_gt_core]

theorem Qs_after_endpoint F XR (c : ℝ → Coeff)
    {p : ℝ × ℝ} (hp : F.data.core.endpoint ≤ p.1) :
    HeatSwitchCone.Qs F XR c p = -1 +
      ((1-F.data.h)*HeatSwitchCone.logI F XR c p -
        StressAlgebra.axialExponent F.data.h * p.2 *
        derivWithin (fun η => HeatSwitchCone.logI F XR c (p.1,η))
          HeatedOutgoing.parameterDomain p.2) /
        (exp (3*p.1/2)*HeatSwitchCone.logE F XR c p) := by
  simp [HeatSwitchCone.Qs,
    OutgoingHistories.W_after_endpoint F.data F.amp_contDiff p.2 hp,
    OutgoingHistories.J_after_endpoint F.reset F.amp p.2 hp,
    OutgoingHistories.dEta_J_after_endpoint F.reset F.amp_contDiff p.2 hp,
    mul_zero, sub_zero, add_zero]

theorem Ns_after_endpoint F XR (c : ℝ → Coeff)
    {p : ℝ × ℝ} (hp : F.data.core.endpoint ≤ p.1) :
    HeatSwitchCone.Ns F XR c p =
      (4*F.data.h*p.2*HeatSwitchCone.logS F XR c p -
        StressAlgebra.coordinateFactor p.2 *
        derivWithin (fun η => HeatSwitchCone.logS F XR c (p.1,η))
          HeatedOutgoing.parameterDomain p.2) / exp p.1 +
      4*StressAlgebra.velocityExponent F.data.h*p.2*HeatSwitchCone.logPi F XR c p -
        StressAlgebra.coordinateFactor p.2 *
        derivWithin (fun η => HeatSwitchCone.logPi F XR c (p.1,η))
          HeatedOutgoing.parameterDomain p.2 := by
  simp [HeatSwitchCone.Ns, OutgoingHistories.M_after_endpoint F.data F.amp p.2 hp,
    OutgoingHistories.dEta_M_after_endpoint F.data F.amp_contDiff p.2 hp,
    show F.logU p = 0 from F.logU_after p.2 hp,
    mul_zero, sub_zero, zero_div, zero_add]

theorem radialB_after_endpoint F XR (c : ℝ → Coeff)
    {p : ℝ × ℝ} (hp : F.data.core.endpoint < p.1) :
    HeatSwitchCone.radialB F XR c p = 0 := by
  rw [HeatSwitchCone.radialB, OutgoingHistories.dY_eq_deriv F.logU_contDiff,
    (show (fun y => F.logU (y,p.2)) =ᶠ[𝓝 p.1] fun _ => 0 by
        filter_upwards [Ioi_mem_nhds hp] with y hy
        exact F.logU_after p.2 hy.le).deriv_eq, deriv_const, mul_zero, zero_div]

theorem radialA_eq_profileSpeed F {XR C}
    (w : CompensationWitness F XR C) {y η}
    (hy : TerminalCone.terminalStart F.data < y)
    (hη : η ∈ HeatedOutgoing.parameterDomain) :
    HeatSwitchCone.radialA F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
        (TerminalCone.profilePoint F y η) := by
  let g : ℝ → ℝ := fun v => TerminalEdgeFactor.profileAngularVelocity
    (normalization F XR) F.data (shift F XR) (η,OutgoingTail.tailEnd F.data-v)
  have he : (fun v => HeatSwitchCone.logE F XR w.coefficients (v,η)) =ᶠ[𝓝 y] g := by
    filter_upwards [Ioi_mem_nhds hy] with v hv
    exact TerminalCone.E_eq_profileAngularVelocity F w.coefficients w.radius_pos hv.le hη
  have hC : 0 < normalization F XR := TerminalPressure.releasedNormalization_pos F.data
    (OutgoingDilation.switchRadius_pos F XR w.radius_pos)
  have hev : HeatSwitchCone.logE F XR w.coefficients (y,η) = g y := he.self_of_nhds
  change HeatSwitchCone.radialA F XR w.coefficients (y,η) =
    TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
      (η,OutgoingTail.tailEnd F.data-y)
  rw [HeatSwitchCone.radialA, he.deriv_eq, hev,
    TerminalEdgeFactor.profileSpeed_eq_log_deriv hC F.data (shift F XR) η
      (OutgoingTail.tailEnd F.data-y) hη,
    (TerminalEdgeFactor.profileAngularVelocity_hasDerivAt_edge
      (normalization F XR) F.data (shift F XR) η (OutgoingTail.tailEnd F.data-y)).deriv]
  change 1-2*deriv g y/g y = _
  have hdg : deriv g y = _ := (((TerminalEdgeFactor.profileAngularVelocity_hasDerivAt_edge
      (normalization F XR) F.data (shift F XR) η (OutgoingTail.tailEnd F.data-y)).comp y
        ((hasDerivAt_id y).const_sub (OutgoingTail.tailEnd F.data)))).deriv
  rw [hdg]
  dsimp [g, comp_def, TerminalCone.profilePoint, TerminalCone.edgeDistance]
  ring

theorem forward_normalization F {XR C}
    (w : CompensationWitness F XR C) {p : ℝ × ℝ}
    (hp : F.data.core.endpoint < p.1)
    (hη : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hQ : HeatSwitchCone.Qs F XR w.coefficients p ≠ 0) :
    HeatSwitchCone.normalP F XR w.coefficients p =
      HeatSwitchCone.radialA F XR w.coefficients p +
        forwardTheta F XR w.coefficients p /
          (HeatSwitchCone.logE F XR w.coefficients p / sqrt (2*XR*exp p.1)) ∧
    HeatSwitchCone.normalJ F XR w.coefficients p =
      forwardAxial F XR w.coefficients p /
        (HeatSwitchCone.logE F XR w.coefficients p / sqrt (2*XR*exp p.1)) := by
  have hE : HeatSwitchCone.logE F XR w.coefficients p ≠ 0 :=
    (w.positive p.2 (XR*exp p.1) hη (mul_pos w.radius_pos (exp_pos _))).ne'
  have hR : sqrt (2*XR*exp p.1) ≠ 0 :=
    (sqrt_pos.2 (mul_pos (mul_pos (by norm_num) w.radius_pos) (exp_pos _))).ne'
  simp [HeatSwitchCone.normalP,HeatSwitchCone.normalJ,HeatSwitchCone.sourceC,
    HeatSwitchCone.sourceJ, radialB_after_endpoint F XR w.coefficients hp,
    zero_mul,zero_div,sub_zero,mul_one,add_zero]
  unfold forwardTheta forwardAxial HeatSwitchCone.stressScale HeatSwitchCone.ratio
  generalize sqrt (2*XR*exp p.1) = r at *
  constructor <;> field_simp [hE,hR,((CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      (TerminalEdgeFactor.eta_sq_le_one hη)).ne' : CoordinateAlgebra.L F.data.h p.2 ≠ 0),hQ] ; ring

/-! ## Exact change from logarithmic to physical histories -/

theorem integral_log_radius (f : ℝ → ℝ) {XR} (hXR : 0 < XR) y :
    (∫ u in Ioc 0 (XR*exp y), f u) =
      XR * ∫ t in Iic y, exp t * f (XR*exp t) := by
  calc
    _ = ∫ u in Ioc 0 (XR*exp y), (fun v => f (XR*v)) (u/XR) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      dsimp
      rw [mul_div_cancel₀ u hXR.ne']
    _ = XR * ∫ v in Ioc 0 (exp y), f (XR*v) := by
      simpa [mul_div_cancel_left₀ _ hXR.ne'] using
        OutgoingDilation.integral_dilate_Ioc (fun v => f (XR*v)) XR (XR*exp y) hXR
    _ = _ := by
      rw [← image_exp_Iic,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
          (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn]
      simp [abs_of_pos (exp_pos _), smul_eq_mul]

theorem sqrt_radius_exp {XR} (hXR : 0 < XR) y :
    sqrt (2*(XR*exp y)) = sqrt (2*XR)*exp (y/2) := by grind [← mul_assoc, sqrt_mul, exp_half]

theorem angularHistory_eq_logI F {XR} (hXR : 0 < XR)
    c {η} (hη : η ∈ HeatedOutgoing.parameterDomain) y :
    angularHistory F XR c η (XR*exp y) =
      (XR*sqrt (2*XR))*HeatSwitchCone.logI F XR c (y,η) := by
  unfold angularHistory
  rw [integral_log_radius _ hXR, (HeatSwitchCone.logI_eq_past_integral F hXR c hη y).2]
  rw [(show (∫ t in Iic y, exp t * HeatedOutgoing.H F XR c (XR*exp t,η)) =
      sqrt (2*XR) * ∫ t in Iic y,
        exp (3*t/2)*HeatSwitchCone.logE F XR c (t,η) by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Iic
      intro t ht
      dsimp
      rw [HeatedOutgoing.H,sqrt_radius_exp hXR]
      unfold HeatSwitchCone.logE
      rw [show 3*t/2=t+t/2 by ring,exp_add]
      ring)]
  ring

theorem energyHistory_eq_logS F {XR} (hXR : 0 < XR)
    c {η} (hη : η ∈ HeatedOutgoing.parameterDomain) y :
    energyHistory F XR c η (XR*exp y) = XR*HeatSwitchCone.logS F XR c (y,η) := by
  unfold energyHistory
  rw [integral_log_radius _ hXR, (HeatSwitchCone.logS_eq_past_integral F hXR c hη y).2]
  congr 1
  apply setIntegral_congr_fun measurableSet_Iic
  intro t ht
  simp [HeatedOutgoing.energyDensity,HeatSwitchCone.logE,HeatedOutgoing.U,
    OutgoingDilation.U,Profile.U,mul_div_cancel_left₀ _ hXR.ne',log_exp]

open HeatSwitchCone (logE logI logS logPi)
open ProfileHistories (radialPartial parameterPartial)

noncomputable def etaDerivative (G : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun η => G (p.1,η)) HeatedOutgoing.parameterDomain p.2

noncomputable def thetaStock (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (1-F.data.h)*logI F XR c p - StressAlgebra.axialExponent F.data.h*p.2*
    etaDerivative (logI F XR c) p - exp (3*p.1/2)*logE F XR c p

noncomputable def thetaWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (XR*sqrt (2*XR))*thetaStock F XR c p / CoordinateAlgebra.L F.data.h p.2 +
    sqrt (2*XR)*exp (p.1/2)*
      (2*radialPartial (logE F XR c) p-logE F XR c p)

noncomputable def axialWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (XR*(4*F.data.h*p.2*logS F XR c p - StressAlgebra.coordinateFactor p.2*
    etaDerivative (logS F XR c) p) + XR*exp p.1*
    (4*StressAlgebra.velocityExponent F.data.h*p.2*logPi F XR c p -
      StressAlgebra.coordinateFactor p.2*etaDerivative (logPi F XR c) p)) /
        CoordinateAlgebra.L F.data.h p.2

noncomputable def angularResidual (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (StressAlgebra.velocityExponent F.data.h*logE F XR c p +
    StressAlgebra.axialExponent F.data.h*p.2*etaDerivative (logE F XR c) p +
    radialPartial (logE F XR c) p) / CoordinateAlgebra.L F.data.h p.2 -
      (2*radialPartial (radialPartial (logE F XR c)) p-logE F XR c p/2) / (XR*exp p.1)

noncomputable def axialResidual (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (-4*StressAlgebra.velocityExponent F.data.h*p.2*logPi F XR c p +
    StressAlgebra.coordinateFactor p.2*etaDerivative (logPi F XR c) p -
    p.2*logE F XR c p^2) / CoordinateAlgebra.L F.data.h p.2

theorem thetaStock_hasDerivAt F {XR C} (w : CompensationWitness F XR C)
    {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (-1) 1) :
    HasDerivAt (fun y => thetaStock F XR w.coefficients (y,p.2))
      (-exp (3*p.1/2)*(StressAlgebra.velocityExponent F.data.h*logE F XR w.coefficients p +
        StressAlgebra.axialExponent F.data.h*p.2*etaDerivative (logE F XR w.coefficients) p +
        radialPartial (logE F XR w.coefficients) p)) p.1 := by
  have he := ProfileHistories.radialPartial_hasDerivAt
    HeatSwitchHistoryDerivatives.interiorDomain (HeatSwitchHistoryDerivatives.logE_contDiffOn F w)
      (show p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hp⟩)
  convert! ((((HeatSwitchHistoryDerivatives.logI_hasDerivAt F w p ⟨hp.1.le,hp.2.le⟩).const_mul (1-F.data.h)).sub
      ((HeatSwitchHistoryDerivatives.logI_eta_hasDerivAt F w p hp).const_mul (StressAlgebra.axialExponent F.data.h*p.2))).sub (((((hasDerivAt_id p.1).const_mul (3 : ℝ)).div_const 2).exp).mul he)) using 1
  dsimp [thetaStock,etaDerivative,StressAlgebra.velocityExponent,id_eq]
  ring

theorem thetaWeight_hasDerivAt F {XR C} (w : CompensationWitness F XR C)
    {p} (hp : p.2 ∈ Ioo (-1) 1) :
    HasDerivAt (fun y => thetaWeight F XR w.coefficients (y,p.2))
      (-(XR*exp p.1)*sqrt (2*(XR*exp p.1))*angularResidual F XR w.coefficients p) p.1 := by
  have hm : p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier := ⟨mem_univ _,hp⟩
  have hs := HeatSwitchHistoryDerivatives.logE_contDiffOn F w
  convert! ((((thetaStock_hasDerivAt F w hp).const_mul (XR*sqrt (2*XR))).div_const
      (CoordinateAlgebra.L F.data.h p.2)).fun_add
        (((((hasDerivAt_id p.1).div_const 2).exp).const_mul (sqrt (2*XR))).fun_mul (((ProfileHistories.radialPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain
            (ProfileHistories.radialPartial_smooth HeatSwitchHistoryDerivatives.interiorDomain hs) hm).const_mul 2).fun_sub (ProfileHistories.radialPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain hs hm)))) using 1
  dsimp [angularResidual,id_eq]
  rw [sqrt_radius_exp w.radius_pos,
    show 3*p.1/2=p.1+p.1/2 by ring,exp_add]
  have hL : CoordinateAlgebra.L F.data.h p.2 ≠ 0 :=
    (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      (TerminalEdgeFactor.eta_sq_le_one ⟨hp.1.le,hp.2.le⟩)).ne'
  field_simp [(mul_ne_zero w.radius_pos.ne' (exp_ne_zero _) : XR*exp p.1 ≠ 0),hL,w.radius_pos.ne',exp_ne_zero] ; ring

theorem axialWeight_hasDerivAt F {XR C} (w : CompensationWitness F XR C)
    {p} (hp : p.2 ∈ Ioo (-1) 1) (hy : F.data.core.endpoint ≤ p.1) :
    HasDerivAt (fun y => axialWeight F XR w.coefficients (y,p.2))
      (-(XR*exp p.1)*axialResidual F XR w.coefficients p) p.1 := by
  convert! ((((((HeatSwitchHistoryDerivatives.logS_hasDerivAt F w p ⟨hp.1.le,hp.2.le⟩).const_mul (4*F.data.h*p.2)).fun_sub
      ((HeatSwitchHistoryDerivatives.logS_eta_hasDerivAt F w p hp).const_mul (StressAlgebra.coordinateFactor p.2))).const_mul XR).fun_add
      (((Real.hasDerivAt_exp p.1).const_mul XR).fun_mul
        (((HeatSwitchHistoryDerivatives.logPi_hasDerivAt F w p ⟨hp.1.le,hp.2.le⟩).const_mul (4*StressAlgebra.velocityExponent F.data.h*p.2)).fun_sub
          ((HeatSwitchHistoryDerivatives.logPi_eta_hasDerivAt F w p hp).const_mul (StressAlgebra.coordinateFactor p.2))))).div_const
            (CoordinateAlgebra.L F.data.h p.2)) using 1
  dsimp [axialResidual,etaDerivative]
  rw [F.logU_after p.2 hy]
  unfold StressAlgebra.velocityExponent
  ring

theorem thetaWeight_eq_forward F {XR C} (w : CompensationWitness F XR C)
    {p} (hp : p.2 ∈ Ioo (-1) 1) (hy : F.data.core.endpoint ≤ p.1) :
    thetaWeight F XR w.coefficients p =
      2*(XR*exp p.1)*forwardTheta F XR w.coefficients p := by
  have hE : logE F XR w.coefficients p ≠ 0 :=
    (w.positive p.2 (XR*exp p.1) ⟨hp.1.le,hp.2.le⟩ (mul_pos w.radius_pos (exp_pos _))).ne'
  have hR : sqrt (2*XR) ≠ 0 := (sqrt_pos.2 (mul_pos (by norm_num) w.radius_pos)).ne'
  have hR2 := sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) w.radius_pos.le)
  unfold thetaWeight forwardTheta HeatSwitchCone.radialA thetaStock etaDerivative
  rw [Qs_after_endpoint F XR w.coefficients hy,(ProfileHistories.radialPartial_hasDerivAt
      HeatSwitchHistoryDerivatives.interiorDomain (HeatSwitchHistoryDerivatives.logE_contDiffOn F w)
        (show p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hp⟩)).deriv,
    show 2*XR*exp p.1=2*(XR*exp p.1) by ring,sqrt_radius_exp w.radius_pos,
    show 3*p.1/2=p.1+p.1/2 by ring,exp_add]
  generalize sqrt (2*XR) = r at *
  field_simp [hE,((CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      (TerminalEdgeFactor.eta_sq_le_one ⟨hp.1.le,hp.2.le⟩)).ne' : CoordinateAlgebra.L F.data.h p.2 ≠ 0),hR,exp_ne_zero]
  generalize logE F XR w.coefficients p = e
  generalize radialPartial (logE F XR w.coefficients) p = ey
  generalize logI F XR w.coefficients p = i
  generalize derivWithin (fun η => logI F XR w.coefficients (p.1,η))
    HeatedOutgoing.parameterDomain p.2 = im
  rw [(show XR=r^2/2 by linarith [hR2]),(show exp p.1 = exp (p.1/2)^2 by rw [pow_two,← exp_add,add_halves])]
  ring

theorem axialWeight_eq_forward F {XR C} (w : CompensationWitness F XR C)
    {p} (hy : F.data.core.endpoint ≤ p.1) :
    axialWeight F XR w.coefficients p =
      sqrt (2*XR*exp p.1)*forwardAxial F XR w.coefficients p := by
  have hR : sqrt (2*XR*exp p.1) ≠ 0 :=
    (sqrt_pos.2 (mul_pos (mul_pos (by norm_num) w.radius_pos) (exp_pos _))).ne'
  unfold axialWeight forwardAxial etaDerivative
  rw [Ns_after_endpoint F XR w.coefficients hy]
  generalize sqrt (2*XR*exp p.1) = r at *
  by_cases hL : CoordinateAlgebra.L F.data.h p.2 = 0
  · simp [hL]
  field_simp [hR,hL,exp_ne_zero] ; ring

/-! ## Genuine physical derivatives of logarithmic profiles -/

noncomputable def logPoint (XR : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (log (p.1/XR),p.2)
noncomputable def radialLift (XR : ℝ) (G : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ := G (logPoint XR p)

theorem logPoint_contDiffAt {XR} (hXR : 0 < XR) {p} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (logPoint XR) p :=
  ((contDiffAt_fst.div_const XR).log (div_pos hp hXR).ne').prodMk contDiffAt_snd

theorem radialLift_contDiffAt {XR} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    ContDiffAt ℝ ∞ (radialLift XR G) p :=
  (hG.contDiffAt (HeatSwitchHistoryDerivatives.interiorDomain.isOpen.mem_nhds
    (show logPoint XR p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from
      ⟨mem_univ _,hη⟩))).comp p (logPoint_contDiffAt hXR hp)

theorem log_radius_hasDerivAt {XR X} (hXR : 0 < XR) (hX : 0 < X) :
    HasDerivAt (fun x => log (x/XR)) (1/X) X := by
  convert! ((hasDerivAt_id X).div_const XR).log (div_pos hX hXR).ne' using 1
  simp [id_eq]
  field_simp [hXR.ne',hX.ne']

theorem radialLift_partialX {XR} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    SimilarityProfile.partialX (radialLift XR G) p = radialPartial G (logPoint XR p)/p.1 := by
  have hg := (hG.contDiffAt (HeatSwitchHistoryDerivatives.interiorDomain.isOpen.mem_nhds
    (show logPoint XR p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from
      ⟨mem_univ _,hη⟩))).differentiableAt (by simp)
  have he := (LeadingStress.partialX_hasDerivAt ((radialLift_contDiffAt hXR hG hp hη).differentiableAt (by simp))).unique (hg.hasFDerivAt.comp_hasDerivAt p.1
      ((log_radius_hasDerivAt hXR hp).prodMk (hasDerivAt_const p.1 p.2)))
  rw [SimilarityProfile.fderiv_inner_apply] at he
  simp [mul_zero,add_zero,mul_one_div] at he
  exact he

theorem radialLift_partialEta {XR} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    SimilarityProfile.partialEta (radialLift XR G) p = parameterPartial G (logPoint XR p) := by
  simpa [SimilarityProfile.partialEta,parameterPartial] using ((((radialLift_contDiffAt hXR hG hp hη).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique (((hG.contDiffAt (HeatSwitchHistoryDerivatives.interiorDomain.isOpen.mem_nhds
            (show logPoint XR p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from
              ⟨mem_univ _,hη⟩))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 (log (p.1/XR))).prodMk (hasDerivAt_id p.2))))

theorem radialLift_partialXX {XR} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    SimilarityProfile.partialX (SimilarityProfile.partialX (radialLift XR G)) p =
      (radialPartial (radialPartial G) (logPoint XR p)-radialPartial G (logPoint XR p))/p.1^2 := by
  have hG' := ProfileHistories.radialPartial_smooth HeatSwitchHistoryDerivatives.interiorDomain hG
  have hd := ((LeadingStress.partialX_hasDerivAt
    ((radialLift_contDiffAt hXR hG' hp hη).differentiableAt (by simp))).div
      (hasDerivAt_id p.1) hp.ne').congr_of_eventuallyEq (show (fun x => SimilarityProfile.partialX (radialLift XR G) (x,p.2)) =ᶠ[𝓝 p.1]
      fun x => radialLift XR (radialPartial G) (x,p.2)/x by
          filter_upwards [Ioi_mem_nhds hp] with x hx
          exact radialLift_partialX hXR hG hx hη)
  rw [radialLift_partialX hXR hG' hp hη] at hd
  exact ((LeadingStress.partialX_hasDerivAt
      ((SimilarityProfile.partialX_smoothAt (radialLift_contDiffAt hXR hG hp hη) (m := ∞) (by simp)).differentiableAt (by simp))).unique hd).trans (by dsimp [radialLift]; field_simp [hp.ne'])

theorem logE_radialLift F {XR} (hXR : 0 < XR) (c : ℝ → Coeff)
    {p} (hp : 0 < p.1) : radialLift XR (logE F XR c) p = HeatedOutgoing.E F XR c p := by
  unfold radialLift logPoint logE
  dsimp
  rw [exp_log (div_pos hp hXR),mul_div_cancel₀ _ hXR.ne',Prod.mk.eta]

theorem logPi_radialLift F {XR C} (w : CompensationWitness F XR C)
    {p} (hp : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    radialLift XR (logPi F XR w.coefficients) p = HeatedOutgoing.Pi F XR w.coefficients p := by
  unfold radialLift
  rw [HeatSwitchCone.logPi_eq_canonical F w (logPoint XR p) hη]
  dsimp [logPoint]
  rw [exp_log (div_pos hp w.radius_pos),mul_div_cancel₀ _ w.radius_pos.ne',Prod.mk.eta]

noncomputable def physicalLog (h b XR : ℝ) (G : (ℝ × ℝ) → ℝ) : SimilarityProfile.PhysicalProfile :=
  SimilarityProfile.pullback h b (radialLift XR G)

noncomputable def amplitudeOperator (V : SimilarityProfile.PhysicalProfile)
    (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  SimilarityProfile.partialT V p - 2*p.2.1*SimilarityProfile.partialS (SimilarityProfile.partialS V) p -
    2*SimilarityProfile.partialS V p + V p/(2*p.2.1)

theorem physicalLog_amplitudeOperator {h b XR} (hh : 0 < h) (hh' : h < 1/2) (hXR : 0 < XR)
    {G : (ℝ × ℝ) → ℝ} (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    amplitudeOperator (physicalLog h b XR G) p =
      SimilarityProfile.q h p^(b-1) *
        (((-b)*G (logPoint XR (SimilarityProfile.inner h p)) +
          CoordinateAlgebra.D h*SimilarityProfile.eta h p*parameterPartial G (logPoint XR (SimilarityProfile.inner h p)) +
          radialPartial G (logPoint XR (SimilarityProfile.inner h p))) /
            CoordinateAlgebra.L h (SimilarityProfile.eta h p) -
          (2*radialPartial (radialPartial G) (logPoint XR (SimilarityProfile.inner h p)) -
            G (logPoint XR (SimilarityProfile.inner h p))/2)/SimilarityProfile.X h p) := by
  have hq := SimilarityProfile.q_pos hh hh' ht
  have hx : 0 < (SimilarityProfile.inner h p).1 := div_pos hs hq
  have hA : (SimilarityProfile.inner h p).2 ∈ Ioo (-1) 1 := by
    change SimilarityProfile.eta h p ∈ Ioo (-1) 1
    have he := SimilarityProfile.eta_sq_lt_one hh hh' ht
    constructor <;> linarith [sq_nonneg (SimilarityProfile.eta h p+1),sq_nonneg (SimilarityProfile.eta h p-1)]
  have hd := radialLift_contDiffAt hXR hG hx hA
  unfold amplitudeOperator physicalLog
  rw [SimilarityProfile.partialT_pullback hh hh' ht (hd.differentiableAt (by simp)),
    SimilarityProfile.partialS_partialS_pullback hh hh' ht (hd.of_le two_le_infty),
    SimilarityProfile.partialS_pullback hh hh' ht (hd.differentiableAt (by simp))]
  simp [SimilarityProfile.pullback,SimilarityProfile.T,CoordinateAlgebra.timeCoeff]
  rw [radialLift_partialX hXR hG hx hA,radialLift_partialEta hXR hG hx hA,
    radialLift_partialXX hXR hG hx hA]
  simp [radialLift,SimilarityProfile.inner]
  rw [show b-2=(b-1)-1 by ring]
  simp [rpow_sub_one hq.ne']
  rw [← SlowExpansionResidual.q_mul_X hh hh' ht]
  dsimp [SimilarityProfile.inner] at hx ⊢
  field_simp [hq.ne',hx.ne',(SimilarityProfile.L_pos hh hh' ht).ne']
  ring

theorem physicalLog_angularResidual F {XR C} (w : CompensationWitness F XR C)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    amplitudeOperator (physicalLog F.data.h (-TerminalPressure.amplitudeExponent F.data.h)
      XR (logE F XR w.coefficients)) p =
      SimilarityProfile.q F.data.h p^(-TerminalPressure.amplitudeExponent F.data.h-1) *
        angularResidual F XR w.coefficients (logPoint XR (SimilarityProfile.inner F.data.h p)) := by
  rw [physicalLog_amplitudeOperator F.data.h_pos F.data.h_lt_half w.radius_pos
    (HeatSwitchHistoryDerivatives.logE_contDiffOn F w) ht hs]
  have hx : 0 < SimilarityProfile.X F.data.h p :=
    div_pos hs (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht)
  unfold angularResidual etaDerivative
  rw [HeatSwitchHistoryDerivatives.within_parameter_eq (HeatSwitchHistoryDerivatives.logE_contDiffOn F w) (⟨mem_univ _,(show SimilarityProfile.eta F.data.h p ∈ Ioo (-1) 1 by
      have he := SimilarityProfile.eta_sq_lt_one F.data.h_pos F.data.h_lt_half ht
      constructor <;> linarith [sq_nonneg (SimilarityProfile.eta F.data.h p+1),sq_nonneg (SimilarityProfile.eta F.data.h p-1)])⟩ : logPoint XR (SimilarityProfile.inner F.data.h p) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier)]
  simp [logPoint,SimilarityProfile.inner,exp_log (div_pos hx w.radius_pos),
    mul_div_cancel₀ _ w.radius_pos.ne',TerminalPressure.amplitudeExponent,StressAlgebra.velocityExponent,
    StressAlgebra.axialExponent,CoordinateAlgebra.D,neg_neg]

theorem physicalLog_axialResidual F {XR C} (w : CompensationWitness F XR C)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    SimilarityProfile.partialZ (physicalLog F.data.h (-2*TerminalPressure.amplitudeExponent F.data.h)
      XR (logPi F XR w.coefficients)) p =
      SimilarityProfile.q F.data.h p^(-TerminalPressure.amplitudeExponent F.data.h-1) *
        axialResidual F XR w.coefficients (logPoint XR (SimilarityProfile.inner F.data.h p)) := by
  have hx : 0 < (SimilarityProfile.inner F.data.h p).1 := div_pos hs (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht)
  have hA : (SimilarityProfile.inner F.data.h p).2 ∈ Ioo (-1) 1 := by
    change SimilarityProfile.eta F.data.h p ∈ Ioo (-1) 1
    have he := SimilarityProfile.eta_sq_lt_one F.data.h_pos F.data.h_lt_half ht
    constructor <;> linarith [sq_nonneg (SimilarityProfile.eta F.data.h p+1),sq_nonneg (SimilarityProfile.eta F.data.h p-1)]
  have hm : logPoint XR (SimilarityProfile.inner F.data.h p) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier :=
    ⟨mem_univ _,hA⟩
  have hg := HeatSwitchHistoryDerivatives.logPi_contDiffOn F w
  unfold physicalLog
  rw [SimilarityProfile.partialZ_pullback F.data.h_pos F.data.h_lt_half ht ((radialLift_contDiffAt w.radius_pos hg hx hA).differentiableAt (by simp))]
  simp only [SimilarityProfile.pullback,SimilarityProfile.Z,CoordinateAlgebra.axialCoeff]
  rw [radialLift_partialX w.radius_pos hg hx hA,radialLift_partialEta w.radius_pos hg hx hA,((ProfileHistories.radialPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain hg hm).unique (HeatSwitchHistoryDerivatives.logPi_hasDerivAt F w
      (logPoint XR (SimilarityProfile.inner F.data.h p)) ⟨hA.1.le,hA.2.le⟩))]
  unfold axialResidual etaDerivative
  rw [HeatSwitchHistoryDerivatives.within_parameter_eq hg hm]
  rw [(show -2*TerminalPressure.amplitudeExponent F.data.h-CoordinateAlgebra.D F.data.h =
      -TerminalPressure.amplitudeExponent F.data.h-1 by
      unfold TerminalPressure.amplitudeExponent CoordinateAlgebra.D
      ring)]
  simp only [radialLift,logPoint,SimilarityProfile.inner,StressAlgebra.coordinateFactor,
    StressAlgebra.velocityExponent,TerminalPressure.amplitudeExponent,CoordinateAlgebra.d]
  dsimp only [SimilarityProfile.inner] at hx
  field_simp [hx.ne',(SimilarityProfile.L_pos F.data.h_pos F.data.h_lt_half ht).ne']
  ring

theorem amplitudeOperator_congr {V W : SimilarityProfile.PhysicalProfile}
    {p} (he : V =ᶠ[𝓝 p] W) :
    amplitudeOperator V p = amplitudeOperator W p := by
  have hSS : SimilarityProfile.partialS (SimilarityProfile.partialS V) p =
      SimilarityProfile.partialS (SimilarityProfile.partialS W) p :=
    congrArg (fun A : SimilarityProfile.PhysicalPoint →L[ℝ] ℝ => A (0,(1,0))) (show SimilarityProfile.partialS V =ᶠ[𝓝 p] SimilarityProfile.partialS W by
        filter_upwards [he.fderiv (𝕜 := ℝ)] with z hz
        exact congrArg (fun A => A (0,(1,0))) hz).fderiv_eq
  unfold amplitudeOperator
  rw [hSS]
  unfold SimilarityProfile.partialT SimilarityProfile.partialS
  rw [he.fderiv_eq,he.self_of_nhds]

noncomputable def terminalAmplitude (C : ℝ) (d : OutgoingTail.TailData) (y0 : ℝ)
    (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  TerminalStress.physicalHeat C (1+d.h) p * TerminalStress.flattening d.h
    (TerminalPressure.outgoingTaper d y0) p

theorem terminalAmplitude_operator C d y0
    {t r z} (ht : t < 1) (hr : 0 < r) :
    amplitudeOperator (terminalAmplitude C d y0) (TerminalStress.radiusPoint t r z) =
      TerminalStress.leadingResidual C d.h (TerminalPressure.outgoingTaper d y0) t r z := by
  have hp : (TerminalStress.radiusPoint t r z).1 < 1 := ht
  have hs : 0 < (TerminalStress.radiusPoint t r z).2.1 := by simp_all [TerminalStress.radiusPoint]
  have hf : ContDiffAt ℝ 2 (TerminalPressure.outgoingTaper d y0)
      (log (SimilarityProfile.X d.h (TerminalStress.radiusPoint t r z))) :=
    (TerminalPressure.outgoingTaper_contDiff d y0).contDiffAt.of_le two_le_infty
  have hA : ContDiffAt ℝ 2 (terminalAmplitude C d y0) (TerminalStress.radiusPoint t r z) :=
    ((TerminalStress.physicalHeat_contDiffAt C (by linarith [d.h_pos]) hp hs).of_le two_le_infty).mul
      (TerminalStress.flattening_contDiffAt d.h_pos d.h_lt_half hp hs hf)
  have he := TerminalStress.terminal_radial_residual C d.h_pos d.h_lt_half ht hr hf
  change deriv (fun u => terminalAmplitude C d y0 (TerminalStress.radiusPoint u r z)) t -
    (deriv (deriv (TerminalStress.radialSlice (terminalAmplitude C d y0) t z)) r +
      deriv (TerminalStress.radialSlice (terminalAmplitude C d y0) t z) r/r -
      terminalAmplitude C d y0 (TerminalStress.radiusPoint t r z)/r^2) =
        TerminalStress.leadingResidual C d.h (TerminalPressure.outgoingTaper d y0) t r z at he
  have htd : deriv (fun u => terminalAmplitude C d y0 (TerminalStress.radiusPoint u r z)) t =
      SimilarityProfile.partialT (terminalAmplitude C d y0) (TerminalStress.radiusPoint t r z) :=
    (TerminalStress.timeSlice_hasDerivAt (hA.differentiableAt (by norm_num))).deriv
  rw [htd,
    TerminalStress.radialSlice_second hA,
    (TerminalStress.radialSlice_hasDerivAt (hA.differentiableAt (by norm_num))).deriv] at he
  apply Eq.trans _ he
  unfold amplitudeOperator
  dsimp [TerminalStress.radiusPoint]
  field_simp [hr.ne'] ; ring

theorem terminal_germs F {XR C} (w : CompensationWitness F XR C)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR) + 1/5) :
    physicalLog F.data.h (-TerminalPressure.amplitudeExponent F.data.h) XR (logE F XR w.coefficients)
        =ᶠ[𝓝 p] terminalAmplitude (normalization F XR) F.data (shift F XR) ∧
    physicalLog F.data.h (-2*TerminalPressure.amplitudeExponent F.data.h) XR (logPi F XR w.coefficients)
        =ᶠ[𝓝 p] TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR) := by
  have hev : ∀ᶠ q in 𝓝 p, q.1 < 1 ∧ 0 < q.2.1 ∧
      1/2 < log (SimilarityProfile.X F.data.h q / OutgoingDilation.switchRadius F XR)+1/5 := by
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds ht),
      continuousAt_snd.fst.eventually (Ioi_mem_nhds hs),(((((SimilarityProfile.inner_smoothAt F.data.h_pos F.data.h_lt_half ht).continuousAt.fst).div_const _).log
          (div_pos (div_pos hs (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht)) (OutgoingDilation.switchRadius_pos F XR w.radius_pos)).ne').add_const _ : ContinuousAt (fun q => log (SimilarityProfile.X F.data.h q /
      OutgoingDilation.switchRadius F XR) + 1/5) p).eventually (Ioi_mem_nhds hfull)] with q hqt hqs hqf
    exact ⟨hqt,hqs,hqf⟩
  constructor <;> filter_upwards [hev] with q hq
  · have hx := div_pos hq.2.1 (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half hq.1)
    unfold physicalLog SimilarityProfile.pullback
    rw [logE_radialLift F w.radius_pos w.coefficients hx]
    exact physicalAngular_eq_terminal F w.radius_pos w.coefficients hq.1 hq.2.1 hq.2.2.le
  · unfold physicalLog SimilarityProfile.pullback
    rw [logPi_radialLift F w (div_pos hq.2.1 (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half hq.1)) (show SimilarityProfile.eta F.data.h q ∈ HeatedOutgoing.parameterDomain by
        have he := SimilarityProfile.eta_sq_lt_one F.data.h_pos F.data.h_lt_half hq.1
        constructor <;> linarith [sq_nonneg (SimilarityProfile.eta F.data.h q+1),sq_nonneg (SimilarityProfile.eta F.data.h q-1)])]
    exact (fun {XR : ℝ} hXR
    c {p : SimilarityProfile.PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1/2 ≤ log (SimilarityProfile.X F.data.h p /
    OutgoingDilation.switchRadius F XR) + 1/5) ↦ show physicalPressure F XR c p =
    TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR) p by
        let q := SimilarityProfile.q F.data.h p
        let η := SimilarityProfile.eta F.data.h p
        let A := TerminalPressure.amplitudeExponent F.data.h
        have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
        change q^(-2*A) * (-(1/2 : ℝ) * ∫ u in Ioi (p.2.1/q),
            HeatedOutgoing.canonicalKernel F XR c η u) =
          -(∫ u in Ioi p.2.1, TerminalStress.swirlCoefficient (normalization F XR) F.data.h
            (TerminalPressure.outgoingTaper F.data (shift F XR)) (p.1,(u,p.2.2))^2)
        rw [(setIntegral_congr_fun (μ := volume) measurableSet_Ioi (show ∀ u ∈ Ioi p.2.1,
            TerminalStress.swirlCoefficient (normalization F XR) F.data.h
                (TerminalPressure.outgoingTaper F.data (shift F XR)) (p.1,(u,p.2.2)) ^ 2 =
              (q^(-2*A)/(2*q)) * HeatedOutgoing.canonicalKernel F XR c η (u/q) by
            intro u hu
            have hup : 0 < u := hs.trans hu
            have ha := physicalAngular_eq_terminal F hXR c (p := (p.1,(u,p.2.2))) ht hup
              (full_switch_radial hXR ht hs hfull (u := u) hu.le)
            change q^(-A) * HeatedOutgoing.E F XR c (u/q,η) = _ at ha
            change ((TerminalStress.physicalHeat (normalization F XR) (1+F.data.h) (p.1,(u,p.2.2)) *
              TerminalPressure.outgoingTaper F.data (shift F XR)
                (log (SimilarityProfile.X F.data.h (p.1,(u,p.2.2))))) / sqrt (2*u))^2 = _
            rw [← ha,div_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ 2*u),(show (q^(-A))^2 = q^(-2*A) by
                rw [pow_two,← rpow_add hq]
                congr 1
                ring)]
            unfold HeatedOutgoing.canonicalKernel
            field_simp [hq.ne',hup.ne'])),integral_const_mul,OutgoingDilation.integral_dilate_Ioi
          (HeatedOutgoing.canonicalKernel F XR c η) q p.2.1 hq]
        field_simp [hq.ne']) w.radius_pos w.coefficients hq.1 hq.2.1 hq.2.2.le

theorem terminal_angularResidual F {XR C t r z}
    (w : CompensationWitness F XR C) (ht : t < 1) (hr : 0 < r)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR) + 1/5) :
    TerminalStress.leadingResidual (normalization F XR) F.data.h
      (TerminalPressure.outgoingTaper F.data (shift F XR)) t r z =
      SimilarityProfile.q F.data.h (TerminalStress.radiusPoint t r z)^(-TerminalPressure.amplitudeExponent F.data.h-1) *
        angularResidual F XR w.coefficients
          (logPoint XR (SimilarityProfile.inner F.data.h (TerminalStress.radiusPoint t r z))) := by
  have hs : 0 < (TerminalStress.radiusPoint t r z).2.1 := by simp_all [TerminalStress.radiusPoint]
  rw [← terminalAmplitude_operator (normalization F XR) F.data (shift F XR) ht hr,
    ← amplitudeOperator_congr (terminal_germs F w ht hs hfull).1]
  exact physicalLog_angularResidual F w ht hs

theorem terminal_axialResidual F {XR C} (w : CompensationWitness F XR C)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR) + 1/5) :
    SimilarityProfile.partialZ (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) p =
      SimilarityProfile.q F.data.h p^(-TerminalPressure.amplitudeExponent F.data.h-1) *
        axialResidual F XR w.coefficients (logPoint XR (SimilarityProfile.inner F.data.h p)) := by
  unfold SimilarityProfile.partialZ
  rw [← ((terminal_germs F w ht hs hfull).2).fderiv_eq]
  exact physicalLog_axialResidual F w ht hs

/-! ## Vanishing constants at infinity, obtained from the actual moments -/

theorem powerHistory_identity F {XR X} (hXR : 0 < XR) (hX : 0 < X) :
    (1-F.data.h)*powerHistory F XR X = X*OutgoingDilation.powerH F XR X := by
  rw [(show powerHistory F XR X = HeatTailHistoryLimits.angularAmplitude F XR *
      ∫ u in Ioc 0 X, u^(-F.data.h) by
      unfold powerHistory
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      exact HeatTailHistoryLimits.powerH_eq F hXR hu.1),HeatTailHistoryLimits.powerH_eq F hXR hX,
    ← intervalIntegral.integral_of_le hX.le,
    integral_rpow (Or.inl (by linarith [F.data.h_lt_half] : -1 < -F.data.h)),
    zero_rpow (by linarith [F.data.h_lt_half] : -F.data.h+1 ≠ 0),sub_zero,
    rpow_add_one hX.ne']
  rw [show -F.data.h+1=1-F.data.h by ring]
  field_simp [F.data.one_sub_h_pos.ne']

theorem logPoint_radius {XR} (hXR : 0 < XR) y η :
    logPoint XR (XR*exp y,η) = (y,η) := by
  simp [logPoint,mul_div_cancel_left₀ _ hXR.ne',log_exp]

theorem angularHistory_eta_eq_logI F {XR C} (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) y :
    deriv (angularHistory F XR w.coefficients · (XR*Real.exp y)) η =
      (XR*sqrt (2*XR))*etaDerivative (logI F XR w.coefficients) (y,η) := by
  have hg := HeatSwitchHistoryDerivatives.logI_contDiffOn F w
  rw [(((ProfileHistories.parameterPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain hg
      (show (y,η) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hη⟩)).const_mul
        (XR*sqrt (2*XR))).congr_of_eventuallyEq (show (angularHistory F XR w.coefficients · (XR*Real.exp y)) =ᶠ[𝓝 η]
      fun t => (XR*sqrt (2*XR))*logI F XR w.coefficients (y,t) by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with t ht
      exact angularHistory_eq_logI F w.radius_pos w.coefficients ⟨ht.1.le,ht.2.le⟩ y)).deriv]
  rw [etaDerivative,HeatSwitchHistoryDerivatives.within_parameter_eq hg
    (show (y,η) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hη⟩)]

theorem energyHistory_eta_eq_logS F {XR C} (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) y :
    deriv (energyHistory F XR w.coefficients · (XR*Real.exp y)) η =
      XR*etaDerivative (logS F XR w.coefficients) (y,η) := by
  have hg := HeatSwitchHistoryDerivatives.logS_contDiffOn F w
  rw [(((ProfileHistories.parameterPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain hg
      (show (y,η) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hη⟩)).const_mul XR).congr_of_eventuallyEq (show (energyHistory F XR w.coefficients · (XR*Real.exp y)) =ᶠ[𝓝 η]
      fun t => XR*logS F XR w.coefficients (y,t) by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with t ht
      exact energyHistory_eq_logS F w.radius_pos w.coefficients ⟨ht.1.le,ht.2.le⟩ y)).deriv]
  rw [etaDerivative,HeatSwitchHistoryDerivatives.within_parameter_eq hg
    (show (y,η) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hη⟩)]

theorem pressure_eta_eq_logPi F {XR C} (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) y :
    deriv (fun t => HeatedOutgoing.Pi F XR w.coefficients (XR*exp y,t)) η =
      etaDerivative (logPi F XR w.coefficients) (y,η) := by
  have hg := HeatSwitchHistoryDerivatives.logPi_contDiffOn F w
  rw [((ProfileHistories.parameterPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain hg
      (show (y,η) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hη⟩)).congr_of_eventuallyEq (show (fun t => HeatedOutgoing.Pi F XR w.coefficients (XR*exp y,t)) =ᶠ[𝓝 η]
      fun t => logPi F XR w.coefficients (y,t) by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with t ht
      exact (HeatSwitchCone.logPi_eq_canonical F w (y,t) ⟨ht.1.le,ht.2.le⟩).symm)).deriv]
  rw [etaDerivative,HeatSwitchHistoryDerivatives.within_parameter_eq hg
    (show (y,η) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _,hη⟩)]

theorem H_log_derivative F {XR C} (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) y :
    (XR*exp y)*deriv (fun u => HeatedOutgoing.H F XR w.coefficients (u,η)) (XR*exp y) =
      sqrt (2*XR)*exp (y/2)*
        (radialPartial (logE F XR w.coefficients) (y,η)+logE F XR w.coefficients (y,η)/2) := by
  let X := XR*exp y
  have hX : 0 < X := mul_pos w.radius_pos (exp_pos _)
  have hg := HeatSwitchHistoryDerivatives.logE_contDiffOn F w
  have he := LeadingStress.partialX_hasDerivAt
    ((radialLift_contDiffAt w.radius_pos hg (p := (X,η)) hX hη).differentiableAt (by simp))
  rw [radialLift_partialX w.radius_pos hg hX hη] at he
  rw [((((hasDerivAt_sqrt (show 2*X ≠ 0 by positivity)).comp X
      ((hasDerivAt_id X).const_mul 2)).fun_mul he).congr_of_eventuallyEq (show (fun u => HeatedOutgoing.H F XR w.coefficients (u,η)) =ᶠ[𝓝 X]
      fun u => sqrt (2*u)*radialLift XR (logE F XR w.coefficients) (u,η) by
      filter_upwards [Ioi_mem_nhds hX] with u hu
      rw [logE_radialLift F w.radius_pos w.coefficients (p := (u,η)) hu]
      rfl)).deriv]
  change X*(_*radialLift XR (logE F XR w.coefficients) (X,η) +
    sqrt (2*X)*(radialPartial (logE F XR w.coefficients) (logPoint XR (X,η))/X)) = _
  rw [radialLift,logPoint_radius w.radius_pos y η]
  have hr : sqrt (2*X) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hr2 : sqrt (2*X)^2 = 2*X := sq_sqrt (by positivity)
  rw [← sqrt_radius_exp w.radius_pos y]
  change X*(_*logE F XR w.coefficients (y,η) +
    sqrt (2*X)*(radialPartial (logE F XR w.coefficients) (y,η)/X)) =
      sqrt (2*X)*(radialPartial (logE F XR w.coefficients) (y,η)+logE F XR w.coefficients (y,η)/2)
  generalize sqrt (2*X) = r at *
  field_simp [hX.ne',hr]
  linear_combination -logE F XR w.coefficients (y,η)*hr2

theorem thetaWeight_eq_moments F {XR C} (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) y :
    thetaWeight F XR w.coefficients (y,η) =
      ((1-F.data.h)*(angularHistory F XR w.coefficients η (XR*exp y)-powerHistory F XR (XR*exp y)) -
        StressAlgebra.axialExponent F.data.h*η*
          deriv (angularHistory F XR w.coefficients · (XR*Real.exp y)) η -
        (XR*exp y)*(HeatedOutgoing.H F XR w.coefficients (XR*exp y,η)-
          OutgoingDilation.powerH F XR (XR*exp y))) / CoordinateAlgebra.L F.data.h η -
        2*HeatedOutgoing.H F XR w.coefficients (XR*exp y,η) +
        2*((XR*exp y)*deriv (fun u => HeatedOutgoing.H F XR w.coefficients (u,η)) (XR*exp y)) := by
  rw [angularHistory_eq_logI F w.radius_pos w.coefficients ⟨hη.1.le,hη.2.le⟩,
    angularHistory_eta_eq_logI F w hη,H_log_derivative F w hη]
  simp [HeatedOutgoing.H,sqrt_radius_exp w.radius_pos]
  unfold thetaWeight thetaStock
  simp [show 3*y/2=y+y/2 by ring,exp_add]
  unfold logE
  field_simp [((CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      (TerminalEdgeFactor.eta_sq_le_one ⟨hη.1.le,hη.2.le⟩)).ne' : CoordinateAlgebra.L F.data.h η ≠ 0)]
  linear_combination (powerHistory_identity F w.radius_pos (mul_pos w.radius_pos (exp_pos y)))

theorem axialWeight_eq_moments F {XR C} (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) y :
    axialWeight F XR w.coefficients (y,η) =
      (4*F.data.h*η*energyHistory F XR w.coefficients η (XR*exp y) -
        StressAlgebra.coordinateFactor η*deriv (energyHistory F XR w.coefficients · (XR*Real.exp y)) η +
        4*StressAlgebra.velocityExponent F.data.h*η*((XR*exp y)*HeatedOutgoing.Pi F XR w.coefficients (XR*exp y,η)) -
        StressAlgebra.coordinateFactor η*((XR*exp y)*deriv (fun t => HeatedOutgoing.Pi F XR w.coefficients
          (XR*exp y,t)) η)) / CoordinateAlgebra.L F.data.h η := by
  rw [energyHistory_eq_logS F w.radius_pos w.coefficients ⟨hη.1.le,hη.2.le⟩,
    energyHistory_eta_eq_logS F w hη,pressure_eta_eq_logPi F w hη,
    ← HeatSwitchCone.logPi_eq_canonical F w (y,η) ⟨hη.1.le,hη.2.le⟩]
  unfold axialWeight
  ring

theorem thetaWeight_tendsto_zero F {XR C} (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) :
    Tendsto (fun y => thetaWeight F XR w.coefficients (y,η)) atTop (𝓝 0) := by
  have hb : η ∈ HeatedOutgoing.parameterDomain := ⟨hη.1.le,hη.2.le⟩
  have ht := (((((((HeatTailHistoryLimits.angularHistory_sub_power_tendsto_zero w hb).const_mul (1-F.data.h)).sub ((HeatTailHistoryLimits.angularHistory_eta_tendsto_zero w hη).const_mul (StressAlgebra.axialExponent F.data.h*η))).sub (HeatTailHistoryLimits.mul_H_sub_powerH_tendsto_zero F w.radius_pos w.coefficients hb)).div_const
      (CoordinateAlgebra.L F.data.h η)).sub ((HeatTailHistoryLimits.H_tendsto_zero F w.radius_pos w.coefficients hb).const_mul 2)).add ((HeatTailHistoryLimits.mul_H_deriv_tendsto_zero F w.radius_pos w.coefficients hb).const_mul 2)).comp (tendsto_exp_atTop.const_mul_atTop w.radius_pos : Tendsto (XR*Real.exp ·) atTop atTop)
  simp [mul_zero,sub_zero,zero_div,add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun y => (thetaWeight_eq_moments F w hη y).symm

theorem axialWeight_tendsto_zero F {XR C B}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C)
    {η} (hη : η ∈ Ioo (-1) 1) :
    Tendsto (fun y => axialWeight F XR w.coefficients (y,η)) atTop (𝓝 0) := by
  have hb : η ∈ HeatedOutgoing.parameterDomain := ⟨hη.1.le,hη.2.le⟩
  have ht := (((((HeatTailHistoryLimits.energyHistory_tendsto_zero hF w hb).const_mul (4*F.data.h*η)).sub ((HeatTailHistoryLimits.energyHistory_eta_tendsto_zero hF w hη).const_mul (StressAlgebra.coordinateFactor η))).add
      ((HeatTailHistoryLimits.mul_pressure_tendsto_zero F w.radius_pos w.coefficients hb).const_mul (4*StressAlgebra.velocityExponent F.data.h*η))).sub ((HeatTailHistoryLimits.mul_pressure_eta_tendsto_zero F w.radius_pos w.coefficients hη).const_mul (StressAlgebra.coordinateFactor η))
      |>.div_const (CoordinateAlgebra.L F.data.h η)).comp (tendsto_exp_atTop.const_mul_atTop w.radius_pos : Tendsto (XR*Real.exp ·) atTop atTop)
  simp [mul_zero,sub_zero,zero_div,add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun y => (axialWeight_eq_moments F w hη y).symm

theorem eta_mem_interior {h} (hh : 0 < h) (hh' : h < 1/2)
    {p} (ht : p.1 < 1) :
    SimilarityProfile.eta h p ∈ Ioo (-1) 1 := by
  have he := SimilarityProfile.eta_sq_lt_one hh hh' ht
  constructor <;> linarith [sq_nonneg (SimilarityProfile.eta h p+1),sq_nonneg (SimilarityProfile.eta h p-1)]

theorem full_switch_late F {XR X} (hXR : 0 < XR) (hX : 0 < X)
    (hfull : 1/2 ≤ log (X/OutgoingDilation.switchRadius F XR)+1/5) :
    TerminalCone.terminalStart F.data ≤ log (X/XR) := by
  have he := TerminalCone.tailTime_clock F hXR (log (X/XR))
  rw [exp_log (div_pos hX hXR),mul_div_cancel₀ _ hXR.ne'] at he
  unfold TerminalCone.terminalStart
  linarith

theorem full_switch_radial_strict {F} {XR} (hXR : 0 < XR)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR)+1/5) {u} (hu : p.2.1 ≤ u) :
    1/2 < log (SimilarityProfile.X F.data.h (p.1,(u,p.2.2)) /
      OutgoingDilation.switchRadius F XR)+1/5 := by
  have hq := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have hK := OutgoingDilation.switchRadius_pos F XR hXR
  exact hfull.trans_le (add_le_add_left
    (log_le_log (div_pos (div_pos hs hq : 0 < SimilarityProfile.X F.data.h p) hK) (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hu hq.le : SimilarityProfile.X F.data.h p ≤ SimilarityProfile.X F.data.h (p.1,(u,p.2.2))) hK.le)) _)

noncomputable def regularClock (q XR s : ℝ) : ℝ := log ((s/q)/XR)
noncomputable def radiusClock (q XR r : ℝ) : ℝ := regularClock q XR (r^2/2)

theorem regularClock_hasDerivAt {q XR s} (hq : 0 < q) (hXR : 0 < XR) (hs : 0 < s) :
    HasDerivAt (regularClock q XR) (1/s) s := by
  convert! (log_radius_hasDerivAt hXR (div_pos hs hq)).comp s ((hasDerivAt_id s).div_const q) using 1
  field_simp [hq.ne',hs.ne']

theorem radiusClock_hasDerivAt {q XR r} (hq : 0 < q) (hXR : 0 < XR) (hr : 0 < r) :
    HasDerivAt (radiusClock q XR) (2/r) r := by
  convert! (regularClock_hasDerivAt hq hXR (by positivity : 0 < r^2/2)).comp r
    (RadialHeatProfile.radiusSquared_hasDerivAt r) using 1
  field_simp [hr.ne']

theorem exp_regularClock {q XR s} (hq : 0 < q) (hXR : 0 < XR) (hs : 0 < s) :
    XR*exp (regularClock q XR s) = s/q := by
  rw [regularClock,exp_log (div_pos (div_pos hs hq) hXR),mul_div_cancel₀ _ hXR.ne']

theorem regularClock_tendsto {q XR} (hq : 0 < q) (hXR : 0 < XR) :
    Tendsto (regularClock q XR) atTop atTop :=
  tendsto_log_atTop.comp ((tendsto_id.atTop_div_const hq).atTop_div_const hXR)

theorem radiusClock_tendsto {q XR} (hq : 0 < q) (hXR : 0 < XR) :
    Tendsto (radiusClock q XR) atTop atTop :=
  (regularClock_tendsto hq hXR).comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num))

theorem sqrt_radius_quotient {q r} (_hq : 0 < q) (hr : 0 < r) :
    sqrt (2*(r^2/2/q)) = r/sqrt q := by
  rw [show 2*(r^2/2/q)=r^2/q by ring,sqrt_div (sq_nonneg r),sqrt_sq hr.le]

theorem theta_power_identity {q} (hq : 0 < q) h :
    q^(-h) = q^(-TerminalPressure.amplitudeExponent h-1)*q*sqrt q := by
  calc
    _ = q^((-TerminalPressure.amplitudeExponent h-1)+1+1/2) := by
      congr 1
      unfold TerminalPressure.amplitudeExponent
      ring
    _ = _ := by rw [rpow_add hq,rpow_add hq,rpow_one,sqrt_eq_rpow]

noncomputable def physicalThetaWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (t z r : ℝ) : ℝ :=
  let q := SimilarityProfile.q F.data.h (t,(0,z))
  let η := SimilarityProfile.eta F.data.h (t,(0,z))
  q^(-F.data.h)*thetaWeight F XR c (radiusClock q XR r,η)

noncomputable def physicalAxialWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (t z s : ℝ) : ℝ :=
  let q := SimilarityProfile.q F.data.h (t,(0,z))
  let η := SimilarityProfile.eta F.data.h (t,(0,z))
  q^(-TerminalPressure.amplitudeExponent F.data.h)*axialWeight F XR c (regularClock q XR s,η)

theorem physicalThetaWeight_hasDerivAt F {XR C t r z}
    (w : CompensationWitness F XR C) (ht : t < 1) (hr : 0 < r)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR)+1/5) :
    HasDerivAt (physicalThetaWeight F XR w.coefficients t z)
      (-(r^2*TerminalStress.leadingResidual (normalization F XR) F.data.h
        (TerminalPressure.outgoingTaper F.data (shift F XR)) t r z)) r := by
  let q := SimilarityProfile.q F.data.h (t,(0,z))
  let η := SimilarityProfile.eta F.data.h (t,(0,z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  apply (((thetaWeight_hasDerivAt F w (p := (radiusClock q XR r,η)) (eta_mem_interior F.data.h_pos F.data.h_lt_half ht : η ∈ Ioo (-1) 1)).comp r
      (radiusClock_hasDerivAt hq w.radius_pos hr)).const_mul (q^(-F.data.h))).congr_deriv
  rw [terminal_angularResidual F w ht hr hfull]
  change q^(-F.data.h) *
    ((-(XR*exp (radiusClock q XR r))*sqrt (2*(XR*exp (radiusClock q XR r)))*
      angularResidual F XR w.coefficients (radiusClock q XR r,η))*(2/r)) =
    -(r^2*(q^(-TerminalPressure.amplitudeExponent F.data.h-1)*
      angularResidual F XR w.coefficients (radiusClock q XR r,η)))
  rw [radiusClock,exp_regularClock hq w.radius_pos (by positivity : 0 < r^2/2),
    sqrt_radius_quotient hq hr,theta_power_identity hq F.data.h]
  field_simp [hq.ne',hr.ne',(sqrt_pos.2 hq).ne']

theorem physicalAxialWeight_hasDerivAt F {XR C t s z}
    (w : CompensationWitness F XR C) (ht : t < 1) (hs : 0 < s)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h (t,(s,z)) /
      OutgoingDilation.switchRadius F XR)+1/5) :
    HasDerivAt (physicalAxialWeight F XR w.coefficients t z)
      (-SimilarityProfile.partialZ (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t,(s,z))) s := by
  let q := SimilarityProfile.q F.data.h (t,(0,z))
  let η := SimilarityProfile.eta F.data.h (t,(0,z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  apply (((axialWeight_hasDerivAt F w (p := (regularClock q XR s,η)) (eta_mem_interior F.data.h_pos F.data.h_lt_half ht : η ∈ Ioo (-1) 1) ((terminalStart_after_endpoint F).le.trans (full_switch_late F w.radius_pos (div_pos hs hq : 0 < s/q) hfull.le) : F.data.core.endpoint ≤ regularClock q XR s)).comp s
      (regularClock_hasDerivAt hq w.radius_pos hs)).const_mul (q^(-TerminalPressure.amplitudeExponent F.data.h))).congr_deriv
  rw [terminal_axialResidual F w ht hs hfull]
  change q^(-TerminalPressure.amplitudeExponent F.data.h)*
    ((-(XR*exp (regularClock q XR s))*axialResidual F XR w.coefficients (regularClock q XR s,η))*(1/s)) =
    -(q^(-TerminalPressure.amplitudeExponent F.data.h-1)*axialResidual F XR w.coefficients (regularClock q XR s,η))
  rw [exp_regularClock hq w.radius_pos hs,rpow_sub_one hq.ne']
  field_simp [hq.ne',hs.ne']

theorem physicalThetaWeight_tendsto_zero F {XR C t z}
    (w : CompensationWitness F XR C) (ht : t < 1) :
    Tendsto (physicalThetaWeight F XR w.coefficients t z) atTop (𝓝 0) := by
  have hq := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half (p := (t,(0,z))) ht
  have hA := eta_mem_interior F.data.h_pos F.data.h_lt_half (p := (t,(0,z))) ht
  have h := ((thetaWeight_tendsto_zero F w hA).comp (radiusClock_tendsto hq w.radius_pos)).const_mul
    (SimilarityProfile.q F.data.h (t,(0,z))^(-F.data.h))
  simp [mul_zero] at h
  exact h

theorem physicalAxialWeight_tendsto_zero F {XR C B t z}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C) (ht : t < 1) :
    Tendsto (physicalAxialWeight F XR w.coefficients t z) atTop (𝓝 0) := by
  have h := ((axialWeight_tendsto_zero F hF w (eta_mem_interior F.data.h_pos F.data.h_lt_half (p := (t,(0,z))) ht)).comp (regularClock_tendsto (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half (p := (t,(0,z))) ht) w.radius_pos)).const_mul
    (SimilarityProfile.q F.data.h (t,(0,z))^(-TerminalPressure.amplitudeExponent F.data.h))
  simp [mul_zero] at h
  exact h

theorem terminal_angular_integrable C d y0
    {t r z} (ht : t < 1) (hr : 0 < r) :
    IntegrableOn (fun u => u^2*TerminalStress.leadingResidual C d.h
      (TerminalPressure.outgoingTaper d y0) t u z) (Ioi r) := by
  have hi := TerminalPressure.terminal_forcing_integrable C (z := z) d.h_pos d.h_lt_half ht hr
    (TerminalPressure.outgoingTaper_contDiff d y0) (TerminalPressure.outgoingTaper_plateau d y0)
  apply IntegrableOn.congr_fun (hi.2.2.add hi.1) _ measurableSet_Ioi
  intro u hu
  dsimp only
  rw [TerminalStress.leadingResidual_eq_time_add,mul_add]
  rfl

theorem terminal_axial_integrable {C} (hC : 0 < C) d y0
    {t s z} (ht : t < 1) (hs : 0 < s) :
    IntegrableOn (fun u => SimilarityProfile.partialZ
      (TerminalPressure.outgoingPressure C d y0) (t,(u,z))) (Ioi s) := by
  obtain ⟨R,hY,hR⟩ := (((TerminalStress.logX_radial_tendsto (z := z) d.h_pos d.h_lt_half ht).eventually
      (eventually_ge_atTop (y0+3))).and (eventually_ge_atTop (sqrt (2*s)))).exists
  simpa only [TerminalPressure.outgoingPressure,sq_sqrt (by positivity : 0 ≤ 2*s),
    mul_div_cancel_left₀ s (by norm_num : (2:ℝ)≠0)] using ((TerminalPressure.axialBackwardStress_bound hC d.h_pos d.h_lt_half ht (sqrt_pos.2 (by positivity) : 0 < sqrt (2*s)) hR
        (TerminalPressure.outgoingTaper_contDiff d y0) (TerminalPressure.outgoingTaper_bounds d y0)
        (TerminalPressure.outgoingTaper_deriv_nonneg d y0) (TerminalPressure.outgoingTaper_plateau d y0) hY).1)

theorem physicalAxialWeight_eq_tail F {XR C B t s z}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C)
    (ht : t < 1) (hs : 0 < s)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h (t,(s,z)) /
      OutgoingDilation.switchRadius F XR)+1/5) :
    physicalAxialWeight F XR w.coefficients t z s =
      ∫ u in Ioi s, SimilarityProfile.partialZ
        (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t,(u,z)) := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (show ∀ u ∈ Ici s, HasDerivAt (physicalAxialWeight F XR w.coefficients t z)
      (-SimilarityProfile.partialZ
        (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t,(u,z))) u by
      intro u hu
      exact physicalAxialWeight_hasDerivAt F w ht (hs.trans_le hu)
        (full_switch_radial_strict w.radius_pos ht hs hfull hu)) (terminal_axial_integrable (TerminalCone.normalization_pos F w.radius_pos : 0 < normalization F XR) F.data (shift F XR) (z := z) ht hs).neg (physicalAxialWeight_tendsto_zero F hF w ht)
  rw [integral_neg] at hh
  linarith

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The actual forward angular stress equals the independently defined
backward physical stress.  Its similarity factor is `q^(-A-1/2)`. -/
theorem physical_forwardTheta_eq_terminal F {XR C t r z}
    (w : CompensationWitness F XR C) (ht : t < 1) (hr : 0 < r)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR)+1/5) :
    SimilarityProfile.q F.data.h (TerminalStress.radiusPoint t r z)^(-TerminalPressure.amplitudeExponent F.data.h-1/2) *
      forwardTheta F XR w.coefficients (logPoint XR (SimilarityProfile.inner F.data.h (TerminalStress.radiusPoint t r z))) =
        TerminalStress.terminalStress (normalization F XR) F.data.h
          (TerminalPressure.outgoingTaper F.data (shift F XR)) t z r := by
  let q := SimilarityProfile.q F.data.h (t,(0,z))
  let η := SimilarityProfile.eta F.data.h (t,(0,z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have he : physicalThetaWeight F XR w.coefficients t z r =
      ∫ u in Ioi r, u^2*TerminalStress.leadingResidual (normalization F XR) F.data.h
        (TerminalPressure.outgoingTaper F.data (shift F XR)) t u z := by
    have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (show ∀ u ∈ Ici r, HasDerivAt (physicalThetaWeight F XR w.coefficients t z)
        (-(u^2*TerminalStress.leadingResidual (normalization F XR) F.data.h
          (TerminalPressure.outgoingTaper F.data (shift F XR)) t u z)) u by
        intro u hu
        change r ≤ u at hu
        apply physicalThetaWeight_hasDerivAt F w ht (hr.trans_le hu)
        exact (full_switch_radial_strict w.radius_pos ht
            (show 0 < (TerminalStress.radiusPoint t r z).2.1 by dsimp [TerminalStress.radiusPoint]; positivity)
            hfull (u := u^2/2) (by dsimp [TerminalStress.radiusPoint]; nlinarith))) (terminal_angular_integrable (normalization F XR) F.data (shift F XR) (z := z) ht hr).neg (physicalThetaWeight_tendsto_zero F w ht)
    rw [integral_neg] at hh
    linarith
  change q^(-F.data.h)*thetaWeight F XR w.coefficients (radiusClock q XR r,η) = _ at he
  unfold TerminalStress.terminalStress TerminalStress.backwardStress
  rw [← he,(thetaWeight_eq_forward F w (p := (radiusClock q XR r,η)) (eta_mem_interior F.data.h_pos F.data.h_lt_half ht : η ∈ Ioo (-1) 1) ((terminalStart_after_endpoint F).le.trans (full_switch_late F w.radius_pos (div_pos (by positivity) hq : 0 < r^2/2/q) hfull.le) : F.data.core.endpoint ≤ radiusClock q XR r))]
  change q^(-TerminalPressure.amplitudeExponent F.data.h-1/2)*
    forwardTheta F XR w.coefficients (radiusClock q XR r,η) =
    q^(-F.data.h)*(2*(XR*exp (radiusClock q XR r))*forwardTheta F XR w.coefficients (radiusClock q XR r,η))/r^2
  rw [show -TerminalPressure.amplitudeExponent F.data.h-1/2=-F.data.h-1 by
    unfold TerminalPressure.amplitudeExponent
    ring,rpow_sub_one hq.ne',radiusClock,exp_regularClock hq w.radius_pos (by positivity : 0 < r^2/2)]
  field_simp [hq.ne',hr.ne']

/-- The same witness and the original zero-energy identity also fix the
axial integration constant; the pressure is the actual canonical pressure. -/
theorem physical_forwardAxial_eq_terminal F {XR C B t r z}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C) (ht : t < 1) (hr : 0 < r)
    (hfull : 1/2 < log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR)+1/5) :
    SimilarityProfile.q F.data.h (TerminalStress.radiusPoint t r z)^(-TerminalPressure.amplitudeExponent F.data.h-1/2) *
      forwardAxial F XR w.coefficients (logPoint XR (SimilarityProfile.inner F.data.h (TerminalStress.radiusPoint t r z))) =
        TerminalPressure.axialBackwardStress (normalization F XR) F.data.h
          (TerminalPressure.outgoingTaper F.data (shift F XR)) t z r := by
  let q := SimilarityProfile.q F.data.h (t,(0,z))
  let η := SimilarityProfile.eta F.data.h (t,(0,z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have he := physicalAxialWeight_eq_tail F hF w ht (by positivity : 0 < r^2/2) hfull
  change q^(-TerminalPressure.amplitudeExponent F.data.h)*axialWeight F XR w.coefficients (radiusClock q XR r,η) = _ at he
  unfold TerminalPressure.axialBackwardStress
  change _ = (∫ u in Ioi (r^2/2), SimilarityProfile.partialZ
    (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t,(u,z)))/r
  rw [← he,(axialWeight_eq_forward F w (p := (radiusClock q XR r,η)) ((terminalStart_after_endpoint F).le.trans (full_switch_late F w.radius_pos (div_pos (by positivity) hq : 0 < r^2/2/q) hfull.le) : F.data.core.endpoint ≤ radiusClock q XR r))]
  change q^(-TerminalPressure.amplitudeExponent F.data.h-1/2)*
    forwardAxial F XR w.coefficients (radiusClock q XR r,η) =
    q^(-TerminalPressure.amplitudeExponent F.data.h)*
      (sqrt (2*XR*exp (radiusClock q XR r))*forwardAxial F XR w.coefficients (radiusClock q XR r,η))/r
  rw [show 2*XR*exp (radiusClock q XR r)=2*(XR*exp (radiusClock q XR r)) by ring,
    radiusClock,exp_regularClock hq w.radius_pos (by positivity : 0 < r^2/2),sqrt_radius_quotient hq hr,
    rpow_sub hq,← sqrt_eq_rpow]
  field_simp [hr.ne',(sqrt_pos.2 hq).ne']

theorem normalized_inner F {XR} (hXR : 0 < XR) y
    {η} (hη : η^2 < 1) :
    SimilarityProfile.q F.data.h (TerminalStress.radiusPoint (η^2)
      (TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)) η) = 1 ∧
    SimilarityProfile.inner F.data.h (TerminalStress.radiusPoint (η^2)
      (TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)) η) = (XR*exp y,η) := by
  let r := TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)
  have hq : SimilarityProfile.q F.data.h (TerminalStress.radiusPoint (η^2) r η) = 1 :=
    PhysicalHeatCoordinates.q_normalizedSection F.data.h_pos F.data.h_lt_half hη (r^2/2)
  have he : SimilarityProfile.eta F.data.h (TerminalStress.radiusPoint (η^2) r η) = η :=
    PhysicalHeatCoordinates.eta_normalizedSection F.data.h_pos F.data.h_lt_half hη (r^2/2)
  refine ⟨hq,?_⟩
  change (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint (η^2) r η),
    SimilarityProfile.eta F.data.h (TerminalStress.radiusPoint (η^2) r η)) = _
  rw [he]
  unfold SimilarityProfile.X
  rw [hq,div_one]
  change (r^2/2,η) = _
  rw [(show r^2 = 2*(XR*exp y) by
      rw [TerminalEdgeFactor.profileRadius_square]
      change 2*TerminalEdgeFactor.profileS (TerminalCone.shift F XR) (TerminalCone.edgeDistance F y) = _
      rw [TerminalCone.profileS_clock F hXR])]
  congr 1
  ring

/-- Exact profile stress agreement on the open parameter interval.  The
closed endpoints are handled below by the actual continuous representatives. -/
theorem forward_stresses_eq_profile_interior F {XR C B y η}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data < y) (hη : η ∈ Ioo (-1) 1) :
    forwardTheta F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileAngularStress (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) ∧
    forwardAxial F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileAxialStress (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) := by
  have he2 : η^2 < 1 := TerminalCone.eta_sq_lt_one hη
  let r := TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)
  have hr : 0 < r := TerminalEdgeFactor.profileRadius_pos _ _
  have hn := normalized_inner F w.radius_pos y he2
  have hA : 1/2 < log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint (η^2) r η)/
      OutgoingDilation.switchRadius F XR)+1/5 := by
    have hx := congrArg Prod.fst hn.2
    change SimilarityProfile.X F.data.h (TerminalStress.radiusPoint (η^2) r η) = XR*exp y at hx
    rw [hx,TerminalCone.tailTime_clock F w.radius_pos y]
    unfold TerminalCone.terminalStart at hy
    linarith
  have ht := physical_forwardTheta_eq_terminal F w he2 hr hA
  have hz := physical_forwardAxial_eq_terminal F hF w he2 hr hA
  rw [hn.1,hn.2,logPoint_radius w.radius_pos,one_rpow,one_mul,
    TerminalCone.normalized_angularStress _ F.data _ _ he2] at ht
  rw [hn.1,hn.2,logPoint_radius w.radius_pos,one_rpow,one_mul,
    TerminalCone.normalized_axialStress _ F.data _ _ he2] at hz
  exact ⟨ht,hz⟩

noncomputable def closedLogDomain : Set (ℝ × ℝ) := univ ×ˢ HeatedOutgoing.parameterDomain

theorem controls_continuousOn F {XR C} (w : CompensationWitness F XR C) :
    ContinuousOn (HeatSwitchCone.controls F w) HeatedOutgoing.parameterDomain := continuousOn_const.prodMk (w.smooth.continuousOn.prodMk (w.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1))
      (by exact WithTop.coe_le_coe.2 le_top)))

theorem scalar_fields_continuousOn F {XR C} (w : CompensationWitness F XR C) :
    ContinuousOn (logE F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (HeatSwitchCone.Qs F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (HeatSwitchCone.Ns F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (HeatSwitchCone.radialA F XR w.coefficients) closedLogDomain := by
  let G : (ℝ × ℝ) → HeatSwitchCone.Control × (ℝ × ℝ) := fun p => (HeatSwitchCone.controls F w p.2,p)
  have hc : ContinuousOn G closedLogDomain :=
    ((controls_continuousOn F w).comp continuousOn_snd (fun _ hp => hp.2)).prodMk continuousOn_id
  have he : ContinuousOn (fun p => HeatSwitchCone.value (HeatSwitchCone.freeE F) (G p)) closedLogDomain :=
    (HeatSwitchCone.value_contDiff (HeatSwitchCone.freeE_contDiff F)).continuous.comp_continuousOn hc
  have heq (p : ℝ × ℝ) (hp : p ∈ closedLogDomain) :
      logE F XR w.coefficients p = HeatSwitchCone.value (HeatSwitchCone.freeE F) (G p) :=
    HeatSwitchCone.logE_eq_realize F XR w.coefficients w.radius_pos p hp.2
  have hen (p : ℝ × ℝ) (hp : p ∈ closedLogDomain) :
      HeatSwitchCone.value (HeatSwitchCone.freeE F) (G p) ≠ 0 := by
    rw [← heq p hp]
    exact (w.positive p.2 (XR*exp p.1) hp.2 (mul_pos w.radius_pos (exp_pos _))).ne'
  exact ⟨he.congr heq,(((HeatSwitchCone.angularNumerator_contDiff F).continuous.comp_continuousOn hc).div
      (((continuousOn_const.mul continuousOn_fst).div_const 2).rexp.mul he)
      (fun p hp => mul_ne_zero (exp_ne_zero _) (hen p hp)) : ContinuousOn (fun p => HeatSwitchCone.familyQ F (G p)) closedLogDomain).congr (fun p hp => HeatSwitchCone.Qs_eq_family F w hp.2),
    ((HeatSwitchCone.familyN_contDiff F).continuous.comp_continuousOn hc : ContinuousOn (fun p => HeatSwitchCone.familyN F (G p)) closedLogDomain).congr (fun p hp => HeatSwitchCone.Ns_eq_family F w hp.2),
    (((HeatSwitchCone.radialNumerator_contDiff F).continuous.comp_continuousOn hc).div he hen : ContinuousOn (fun p => HeatSwitchCone.familyA F (G p)) closedLogDomain).congr (fun p hp => HeatSwitchCone.radialA_eq_family F w hp.2)⟩

theorem forward_fields_continuousOn F {XR C} (w : CompensationWitness F XR C) :
    ContinuousOn (forwardTheta F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (forwardAxial F XR w.coefficients) closedLogDomain := by
  obtain ⟨he,hq,hn,ha⟩ := scalar_fields_continuousOn F w
  have hx : ContinuousOn (fun p => XR*exp p.1) closedLogDomain :=
    continuousOn_const.mul continuousOn_fst.rexp
  have hr : ContinuousOn (fun p => sqrt (2*XR*exp p.1)) closedLogDomain :=
    ((continuousOn_const.mul continuousOn_const).mul continuousOn_fst.rexp).sqrt
  have hrn (p : ℝ × ℝ) : sqrt (2*XR*exp p.1) ≠ 0 :=
    (sqrt_pos.2 (mul_pos (mul_pos (by norm_num) w.radius_pos) (exp_pos _))).ne'
  have hl : ContinuousOn (fun p => CoordinateAlgebra.L F.data.h p.2) closedLogDomain :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_snd.pow 2))
  have hln (p : ℝ × ℝ) (hp : p ∈ closedLogDomain) : CoordinateAlgebra.L F.data.h p.2 ≠ 0 :=
    (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half (TerminalEdgeFactor.eta_sq_le_one hp.2)).ne'
  exact ⟨(he.div hr (fun p _ => hrn p)).mul (((hx.mul hq).div hl hln).sub ha),
    (hx.mul hn).div (hl.mul hr) (fun p hp => mul_ne_zero (hln p hp) (hrn p))⟩

noncomputable def terminalMap (F : Profile) (p : ℝ × ℝ) : ℝ × ℝ := (p.2,OutgoingTail.tailEnd F.data-p.1)

theorem terminalMap_continuous F : Continuous (terminalMap F) :=
  continuous_snd.prodMk (continuous_const.sub continuous_fst)

theorem terminal_speed_continuousOn F {XR C} (w : CompensationWitness F XR C) :
    ContinuousOn (fun p => TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR) (terminalMap F p))
      closedLogDomain := by
  apply (TerminalEdgeFactor.profileSpeed_contDiffOn (normalization F XR) F.data (shift F XR)).continuousOn.comp
    (terminalMap_continuous F).continuousOn
  intro p hp
  exact TerminalEdgeFactor.profileDomain_contains_closed (TerminalCone.normalization_pos F w.radius_pos)
    F.data (shift F XR) ⟨hp.2,mem_univ _⟩

/-- Joint closure in log radius and parameter includes the switch-attachment
point and both parameter endpoints, without evaluating physical coordinates
at the singular time `t=1`. -/
theorem forward_stresses_eq_profile F {XR C B y η}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hη : η ∈ HeatedOutgoing.parameterDomain) :
    forwardTheta F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileAngularStress (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) ∧
    forwardAxial F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileAxialStress (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) ∧
    HeatSwitchCone.radialA F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) := by
  let S : Set (ℝ × ℝ) := Ioi (TerminalCone.terminalStart F.data) ×ˢ Ioo (-1) 1
  let T : Set (ℝ × ℝ) := Ici (TerminalCone.terminalStart F.data) ×ˢ HeatedOutgoing.parameterDomain
  have hST : S ⊆ T := by
    intro p hp
    change TerminalCone.terminalStart F.data < p.1 ∧ -1 < p.2 ∧ p.2 < 1 at hp
    change TerminalCone.terminalStart F.data ≤ p.1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1
    exact ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩
  have hTc : T ⊆ closedLogDomain := fun p hp => ⟨mem_univ _,hp.2⟩
  have hTS : T ⊆ closure S := by grind [HeatedOutgoing.parameterDomain, closure_prod_eq, closure_Ioi, subset_refl, closure_Ioo]
  have hs := (TerminalEdgeFactor.profileStress_contDiff (normalization F XR) F.data (shift F XR)).continuous.comp
    (terminalMap_continuous F)
  exact ⟨((show EqOn (forwardTheta F XR w.coefficients)
      (fun p => TerminalEdgeFactor.profileAngularStress (normalization F XR) F.data (shift F XR) (terminalMap F p)) S by
      intro p hp
      exact (forward_stresses_eq_profile_interior F hF w hp.1 hp.2).1).of_subset_closure ((forward_fields_continuousOn F w).1.mono hTc) hs.fst.continuousOn hST hTS) (show (y,η) ∈ T from ⟨hy,hη⟩),
    ((show EqOn (forwardAxial F XR w.coefficients)
        (fun p => TerminalEdgeFactor.profileAxialStress (normalization F XR) F.data (shift F XR) (terminalMap F p)) S by
        intro p hp
        exact (forward_stresses_eq_profile_interior F hF w hp.1 hp.2).2).of_subset_closure ((forward_fields_continuousOn F w).2.mono hTc) hs.snd.continuousOn hST hTS) (show (y,η) ∈ T from ⟨hy,hη⟩),((show EqOn (HeatSwitchCone.radialA F XR w.coefficients)
          (fun p => TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR) (terminalMap F p)) S by
          intro p hp
          exact radialA_eq_profileSpeed F w hp.1 ⟨hp.2.1.le,hp.2.2.le⟩).of_subset_closure ((scalar_fields_continuousOn F w).2.2.2.mono hTc)
        ((terminal_speed_continuousOn F w).mono hTc) hST hTS) (show (y,η) ∈ T from ⟨hy,hη⟩)⟩

theorem logSwirl_eq_profile F {XR C y η} (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hη : η ∈ HeatedOutgoing.parameterDomain) :
    logE F XR w.coefficients (y,η)/sqrt (2*XR*exp y) =
      TerminalEdgeFactor.profileSwirlCoefficient (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) := by
  rw [(show sqrt (2*XR*exp y) =
      TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y) by
      have hs := TerminalEdgeFactor.profileRadius_square (shift F XR) (TerminalCone.edgeDistance F y)
      change TerminalEdgeFactor.profileRadius (TerminalCone.shift F XR) (TerminalCone.edgeDistance F y)^2 =
        2*TerminalEdgeFactor.profileS (TerminalCone.shift F XR) (TerminalCone.edgeDistance F y) at hs
      rw [TerminalCone.profileS_clock F w.radius_pos] at hs
      rw [show 2*XR*exp y=2*(XR*exp y) by ring,← hs,
        sqrt_sq (TerminalEdgeFactor.profileRadius_pos _ _).le]
      rfl)]
  exact congrArg (·/TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)) (TerminalCone.E_eq_profileAngularVelocity F w.coefficients w.radius_pos hy hη)

theorem normalP_eq_profile F {XR C B y η}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hη : η ∈ HeatedOutgoing.parameterDomain) :
    HeatSwitchCone.normalP F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileP (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) := by
  have he := forward_stresses_eq_profile F hF w hy hη
  have hsw := logSwirl_eq_profile F w hy hη
  simp [HeatSwitchCone.normalP,HeatSwitchCone.sourceC,
    radialB_after_endpoint F XR w.coefficients (p := (y,η)) ((terminalStart_after_endpoint F).trans_le hy),
    zero_mul,zero_div,sub_zero,mul_one]
  rw [TerminalEdgeFactor.profileP,← he.2.2,← he.1,← hsw]
  change HeatSwitchCone.stressScale F XR w.coefficients (y,η) = _
  unfold forwardTheta
  dsimp
  rw [mul_div_cancel_left₀ _ (show logE F XR w.coefficients (y,η)/sqrt (2*XR*exp y) ≠ 0 by
      rw [hsw]
      exact (TerminalEdgeFactor.profileSwirlCoefficient_pos (TerminalCone.normalization_pos F w.radius_pos)
        F.data (shift F XR) (y := TerminalCone.profilePoint F y η) hη).ne')]
  unfold HeatSwitchCone.stressScale
  ring

theorem terminal_forward_cone F {XR C B y η}
    (hF : OutgoingProfile.Specification F B) (w : CompensationWitness F XR C)
    (hsmall : TerminalCone.SmallTail F.data) (hXR : TerminalCone.radiusThreshold F ≤ XR)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hy' : y < OutgoingTail.tailEnd F.data)
    (hη : η ∈ HeatedOutgoing.parameterDomain) :
    HeatSwitchCone.TrueAt F XR w.coefficients (y,η) ∧
    HeatSwitchCone.normalP F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileP (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) ∧
    HeatSwitchCone.normalJ F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileJ (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) := by
  have hA := (terminalStart_after_endpoint F).trans_le hy
  have hB := radialB_after_endpoint F XR w.coefficients (p := (y,η)) hA
  have he := forward_stresses_eq_profile F hF w hy hη
  have hP := normalP_eq_profile F hF w hy hη
  have hC := TerminalCone.full_interval_true_cone F hsmall hXR hy hy' hη
  have hD := (TerminalCone.full_interval_direction_margin F hsmall hXR hy hy'.le hη).1
  change 2+F.data.h < TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
    (TerminalCone.profilePoint F y η) at hD
  have hP2 : 2 < HeatSwitchCone.normalP F XR w.coefficients (y,η) := by rw [hP]; exact hC.1
  have hQ : 0 < HeatSwitchCone.Qs F XR w.coefficients (y,η) := by
    have hp0 : 0 < XR*exp y*HeatSwitchCone.Qs F XR w.coefficients (y,η)/CoordinateAlgebra.L F.data.h η := by grind [HeatSwitchCone.normalP, HeatSwitchCone.sourceC, zero_mul, zero_div, sub_zero, mul_one, HeatSwitchCone.stressScale]
    exact (mul_pos_iff_of_pos_left (mul_pos w.radius_pos (exp_pos y))).1
      ((div_pos_iff_of_pos_right (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half (TerminalEdgeFactor.eta_sq_le_one hη) : 0 < CoordinateAlgebra.L F.data.h η)).1 hp0)
  have hJ := (forward_normalization F w (p := (y,η)) hA hη hQ.ne').2
  rw [he.2.1,logSwirl_eq_profile F w hy hη] at hJ
  have hJ' : HeatSwitchCone.normalJ F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileJ (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) := hJ
  have hV : HeatSwitchCone.normalV F XR w.coefficients (y,η) =
      TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR) (TerminalCone.profilePoint F y η) := by
    simp [HeatSwitchCone.normalV,hB,zero_div,zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_one]
    exact he.2.2
  have ha2 : 2 < HeatSwitchCone.radialA F XR w.coefficients (y,η) := by grind [F.data.h_pos]
  refine ⟨?_,hP,hJ'⟩
  unfold HeatSwitchCone.TrueAt
  refine ⟨hQ,by linarith,?_,hP2,?_⟩
  · rw [hV]
    linarith [F.data.h_pos]
  · rw [hV,hP,hJ']
    exact hC.2


end NavierStokes.TerminalHistoryBridge

end
