module

public import NavierStokes.AxisHolomorphicJoint
public import NavierStokes.ReferenceJetBounds
public import NavierStokes.StressActivation
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Function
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
public import Init.SizeOf
public import Init.Tactics
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import NavierStokes.HolomorphicFamily
open intervalIntegral

@[expose] public section

/-!
# A common holomorphic parameter neighborhood through initial activation

All continuations below are explicit integrals of the actual natural slopes.
The complex neighborhood is obtained from compactness and real positivity.
-/

noncomputable section

namespace NavierStokes.ActivationHolomorphic

open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff


abbrev CPoint := ℝ × ℂ
abbrev CField := CPoint → ℂ

def radial (F : CField) (p : CPoint) : ℂ := deriv (fun x => F (x, p.2)) p.1

/-- Joint real smoothness and actual holomorphic parameter slices. -/
structure Regular (S : Set ℝ) (Ω : Set ℂ) (F : CField) : Prop where
  smooth : ContDiffOn ℝ ∞ F (S ×ˢ Ω)
  holomorphic : ∀ x ∈ S, DifferentiableOn ℂ (fun z => F (x, z)) Ω

theorem radial_smooth {S} {Ω} (hS : IsOpen S) (hΩ : IsOpen Ω)
    {F : CField} (hF : ContDiffOn ℝ ∞ F (S ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (radial F) (S ×ˢ Ω) := by
  intro p hp
  exact ((((hF.contDiffAt ((hS.prod hΩ).mem_nhds hp)).comp (p, p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd) : ContDiffAt ℝ ∞ (fun w => F (w.2, w.1.2)) (p, p.1)).fderiv contDiffAt_fst (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

/-- Radial differentiation preserves holomorphy on an arbitrary open radial
domain. The difference quotients converge uniformly on each compact disk. -/
theorem radial_holomorphic {S} {Ω} (hS : IsOpen S) (hΩ : IsOpen Ω)
    {F : CField} (hF : ContDiffOn ℝ ∞ F (S ×ˢ Ω))
    (hhol : ∀ r ∈ S, DifferentiableOn ℂ (fun z => F (r, z)) Ω)
    {r} (hr : r ∈ S) : DifferentiableOn ℂ (fun z => radial F (r, z)) Ω := by
  intro z hz
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds hz)
  let σ := ε / 2
  have hA : closedBall z σ ⊆ Ω :=
    (closedBall_subset_ball (by dsimp [σ]; linarith : σ < ε)).trans hεsub
  let V : ℝ → C(CauchyRestriction.Disk z σ, ℂ) :=
    CompactSmoothFamily.family (closedBall z σ) F
  have hB (s : ℝ) (hs : s ∈ S) (w : CauchyRestriction.Disk z σ) : V s w = F (s, w) :=
    CompactSmoothFamily.family_apply_of_joint (closedBall z σ) hA F hF.continuousOn hs w
  have hd : HasDerivAt V (deriv V r) r :=
    ((CompactSmoothFamily.contDiffOn_family_of_joint (closedBall z σ) S Ω
        hS hΩ hA F hF : ContDiffOn ℝ ∞ V S).contDiffAt (hS.mem_nhds hr)).differentiableAt (by simp) |>.hasDerivAt
  let Q : ℝ → ℂ → ℂ := fun t w => t⁻¹ • (F (r + t, w) - F (r, w))
  have hC : ∀ᶠ t in 𝓝 (0 : ℝ), r + t ∈ S := (continuousAt_const.fun_add continuousAt_id : ContinuousAt (fun t => r + t) 0).eventually
        (hS.mem_nhds (by simpa [add_zero] using hr))
  exact (((show TendstoUniformlyOn Q (fun w => radial F (r, w)) (𝓝[≠] (0 : ℝ)) (ball z σ) by
      rw [tendstoUniformlyOn_iff]
      intro δ hδ
      have ht := Metric.tendsto_nhds.1 hd.tendsto_slope_zero δ hδ
      filter_upwards [ht, hC.filter_mono nhdsWithin_le_nhds] with t ht htr
      intro w hw
      let w' : CauchyRestriction.Disk z σ := ⟨w, ball_subset_closedBall hw⟩
      rw [dist_eq_norm]
      apply (show ‖radial F (r, w) - Q t w‖ ≤
          ‖deriv V r - t⁻¹ • (V (r + t) - V r)‖ by
          simpa [ContinuousMap.sub_apply, ContinuousMap.smul_apply, (fun w ↦ show deriv V r w = radial F (r, w) by
              exact (((ContinuousMap.evalCLM ℝ w).hasFDerivAt.comp_hasDerivAt r hd).congr_of_eventuallyEq (show (V · w) =ᶠ[𝓝 r] (fun s => F (s, w)) by
                  filter_upwards [hS.mem_nhds hr] with s hs
                  exact hB s hs w).symm).deriv.symm),
            hB (r + t) htr, hB r hr, Q, w'] using ((deriv V r - t⁻¹ • (V (r + t) - V r)).norm_coe_le_norm w')).trans_lt
      simpa [dist_eq_norm, norm_sub_rev] using ht).tendstoLocallyUniformlyOn.differentiableOn (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), DifferentiableOn ℂ (Q t) (ball z σ) by
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds] with t ht
      exact (((hhol (r + t) ht).sub (hhol r hr)).const_smul t⁻¹).mono
        (ball_subset_closedBall.trans hA)) isOpen_ball).differentiableAt (ball_mem_nhds z (show 0 < σ by dsimp [σ]; linarith))).differentiableWithinAt

theorem Regular.radial {S} {Ω} {F}
    (hF : Regular S Ω F) (hS : IsOpen S) (hΩ : IsOpen Ω) : Regular S Ω (radial F) :=
  ⟨radial_smooth hS hΩ hF.smooth, fun _ hr => radial_holomorphic hS hΩ hF.smooth hF.holomorphic hr⟩

theorem Regular.mono {S S'} {Ω Ω'} {F}
    (hF : Regular S Ω F) (hS : S' ⊆ S) (hΩ : Ω' ⊆ Ω) : Regular S' Ω' F :=
  ⟨hF.smooth.mono (Set.prod_mono hS hΩ), fun _ hx => (hF.holomorphic _ (hS hx)).mono hΩ⟩

theorem Regular.add {S} {Ω} {F G}
    (hF : Regular S Ω F) (hG : Regular S Ω G) : Regular S Ω (fun p => F p + G p) :=
  ⟨hF.smooth.add hG.smooth, fun x hx => (hF.holomorphic x hx).add (hG.holomorphic x hx)⟩

theorem Regular.mul {S} {Ω} {F G}
    (hF : Regular S Ω F) (hG : Regular S Ω G) : Regular S Ω (fun p => F p * G p) :=
  ⟨hF.smooth.mul hG.smooth, fun x hx => (hF.holomorphic x hx).mul (hG.holomorphic x hx)⟩

theorem Regular.cexp {S} {Ω} {F} (hF : Regular S Ω F) :
    Regular S Ω (fun p => exp (F p)) :=
  ⟨((contDiff_exp : ContDiff ℂ ∞ exp).restrict_scalars ℝ).comp_contDiffOn hF.smooth,
    fun x hx => (hF.holomorphic x hx).cexp⟩

theorem Regular.clog {S} {Ω} {F}
    (hF : Regular S Ω F) (hne : ∀ p ∈ S ×ˢ Ω, F p ∈ slitPlane) :
    Regular S Ω (fun p => log (F p)) := by
  constructor
  · intro p hp
    exact ((contDiffAt_log (hne p hp)).restrict_scalars ℝ |>.comp_contDiffWithinAt p
      (hF.smooth p hp))
  · intro x hx z hz
    exact ((hF.holomorphic x hx z hz).clog (hne (x,z) ⟨hx,hz⟩))

theorem regular_parameter {S} {Ω} {g}
    (hg : AnalyticOnNhd ℂ g Ω) : Regular S Ω (g ·.2) :=
  ⟨(hg.contDiffOn_of_completeSpace.restrict_scalars ℝ).comp contDiffOn_snd (fun _ hp => hp.2),
    fun _ _ => hg.differentiableOn⟩

theorem regular_radius {S} {Ω} {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g S) :
    Regular S Ω (fun p => (g p.1 : ℂ)) :=
  ⟨ofRealCLM.contDiff.comp_contDiffOn (hg.comp contDiffOn_fst (fun _ hp => hp.1)),
    fun x _ => by
      change DifferentiableOn ℂ (fun _ => (g x : ℂ)) Ω
      exact differentiableOn_const _⟩

section CompactIntegral

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {s : Set H} {G : H × ℝ → ℂ}

theorem compact_integral_smooth (hs : IsOpen s)
    (hG : ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ G (p,t)) :
    ContDiffOn ℝ ∞ (fun p => ∫ t in (0 : ℝ)..1, G (p,t)) s := by
  apply SmoothParameterIntegral.contDiffOn_intervalIntegral_of_continuous_jet hs zero_le_one
  · intro t ht p hp
    exact ((hG p hp t ht).comp p (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  · intro k
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    apply (((ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv (fun t p => G (p,t)) k t p ((hG p hp t ht).comp (t,p) (contDiffAt_snd.prodMk contDiffAt_fst) : ContDiffAt ℝ ∞ (Function.uncurry (fun t p => G (p,t))) (t,p))).comp (p,t) (contDiffAt_snd.prodMk contDiffAt_fst)).continuousAt).continuousWithinAt

end CompactIntegral

abbrev Segment := ↥(Icc (0 : ℝ) 1)

def segmentExtend (f : C(Segment, ℂ)) (t : ℝ) : ℂ :=
  f (projIcc 0 1 zero_le_one t)

theorem segmentExtend_continuous f : Continuous (segmentExtend f) :=
  f.continuous.comp continuous_projIcc

theorem segmentIntegral_norm f :
    ‖∫ t in (0 : ℝ)..1, segmentExtend f t‖ ≤ 1 * ‖f‖ := by
  simpa [sub_zero, abs_one, mul_one, one_mul] using (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := segmentExtend f)
      (fun t _ => f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)))

noncomputable def segmentIntegral : C(Segment, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun f := ∫ t in (0 : ℝ)..1, segmentExtend f t
    map_add' := by
      intro f g
      exact intervalIntegral.integral_add
        ((segmentExtend_continuous f).intervalIntegrable 0 1)
        ((segmentExtend_continuous g).intervalIntegrable 0 1)
    map_smul' := by
      intro c f
      exact intervalIntegral.integral_smul c (segmentExtend f)
  } 1 segmentIntegral_norm

def average (F : CField) (p : CPoint) : ℂ := ∫ t in (0 : ℝ)..1, F (t*p.1,p.2)
def primitive (F : CField) (p : CPoint) : ℂ := ∫ x in (0 : ℝ)..p.1, F (x,p.2)

theorem primitive_eq_mul_average F p :
    primitive F p = (p.1 : ℂ) * average F p := by
  simpa [primitive,average,mul_zero,mul_one,real_smul,mul_comm] using (smul_integral_comp_mul_left (fun x => F (x,p.2)) p.1 (a := 0) (b := 1)).symm

theorem Regular.average {S} {Ω} {F}
    (hF : Regular S Ω F) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (hscale : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t*x ∈ S) : Regular S Ω (average F) := by
  constructor
  · unfold ActivationHolomorphic.average
    apply compact_integral_smooth (G := fun q => F (q.2*q.1.1,q.1.2)) (hS.prod hΩ)
    intro p hp t ht
    apply (hF.smooth.contDiffAt ((hS.prod hΩ).mem_nhds ⟨hscale p.1 hp.1 t ht,hp.2⟩) : ContDiffAt ℝ ∞ F (t*p.1,p.2)).comp (p,t) ((contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd)
  · intro x hx
    unfold ActivationHolomorphic.average
    apply (fun {Ω : Set ℂ} hΩ {G : ℂ × ℝ → ℂ}
      (hG : ∀ z ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ G (z,t))
      (hA : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => G (z,t)) Ω) ↦ show DifferentiableOn ℂ (fun z => ∫ t in (0 : ℝ)..1, G (z,t)) Ω by
        let K : Set ℝ := Icc 0 1
        let D : ℂ × ℝ → ℂ →L[ℝ] ℂ := fun p => fderiv ℝ (fun z => G (z,p.2)) p.1
        have hGc : ContinuousOn G (Ω ×ˢ K) := by
          rintro ⟨z,t⟩ ⟨hz,ht⟩
          exact (hG z hz t ht).continuousAt.continuousWithinAt
        apply ((segmentIntegral : C(Segment, ℂ) →L[ℂ] ℂ).differentiable.comp_differentiableOn (show DifferentiableOn ℂ (CompactSmoothFamily.family K G) Ω by
            intro z hz
            apply DifferentiableAt.differentiableWithinAt
            apply HolomorphicFamily.differentiableAt_of_evaluations (CompactSmoothFamily.family K G)
            · exact (CompactSmoothFamily.hasFDerivAt_family K hΩ G D hGc (show ContinuousOn D (Ω ×ˢ K) by
                    rintro ⟨z,t⟩ ⟨hz,ht⟩
                    exact (((hG z hz t ht).comp ((z,t),z) (contDiffAt_snd.prodMk contDiffAt_fst.snd) : ContDiffAt ℝ ∞ (fun w => G (w.2,w.1.2)) ((z,t),z)).fderiv contDiffAt_fst (by simp) : ContDiffAt ℝ ∞ D (z,t)).continuousAt.continuousWithinAt)
                    (fun z hz t => ((hG z hz t t.2).comp z
                      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasFDerivAt) hz).differentiableAt
            · intro t
              apply ((hA t t.2).differentiableAt (hΩ.mem_nhds hz)).congr_of_eventuallyEq
              filter_upwards [hΩ.mem_nhds hz] with w hw
              exact CompactSmoothFamily.family_apply K G w
                (CompactSmoothFamily.slice_continuous hGc hw) t)).congr
        intro z hz
        change (∫ t in (0 : ℝ)..1, G (z,t)) = ∫ t in (0 : ℝ)..1,
          segmentExtend (CompactSmoothFamily.family K G z) t
        apply integral_congr
        intro t ht
        have ht' : t ∈ K := by simpa [K,uIcc_of_le zero_le_one] using ht
        rw [segmentExtend,projIcc_of_mem zero_le_one ht']
        exact (CompactSmoothFamily.family_apply K G z
          (CompactSmoothFamily.slice_continuous hGc hz) ⟨t,ht'⟩).symm) (G := fun q => F (q.2*x,q.1)) hΩ
    · intro z hz t ht
      exact (hF.smooth.contDiffAt ((hS.prod hΩ).mem_nhds ⟨hscale x hx t ht,hz⟩) : ContDiffAt ℝ ∞ F (t*x,z)).comp (z,t) ((contDiffAt_snd.mul contDiffAt_const).prodMk contDiffAt_fst)
    · intro t ht
      exact hF.holomorphic (t*x) (hscale x hx t ht)

theorem Regular.primitive {S} {Ω} {F}
    (hF : Regular S Ω F) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (hscale : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t*x ∈ S) : Regular S Ω (primitive F) := by
  rw [(funext (primitive_eq_mul_average F) : ActivationHolomorphic.primitive F =
      (fun p => (p.1 : ℂ) * ActivationHolomorphic.average F p))]
  exact ((regular_radius (Ω := Ω) (contDiffOn_id : ContDiffOn ℝ ∞ id S)).mul (hF.average hS hΩ hscale))

theorem radial_hasDerivAt {S} {Ω} {F : CField}
    (hS : IsOpen S) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F (S ×ˢ Ω))
    {p : CPoint} (hp : p ∈ S ×ˢ Ω) :
    HasDerivAt (fun x => F (x,p.2)) (radial F p) p.1 :=
  (((hF.contDiffAt ((hS.prod hΩ).mem_nhds hp)).comp p.1
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt

theorem slice_continuous {Ω} {F : CField} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ω)) {z} (hz : z ∈ Ω) :
    Continuous (fun x => F (x,z)) := by
  apply continuous_iff_continuousAt.2
  intro x
  exact ((hF.contDiffAt ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _,hz⟩)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)).continuousAt

def dampedSlope (δ : ℝ) (G : CField) (p : CPoint) : ℂ :=
  (ReferencePath.slopeCutoff δ p.1 : ℂ) * radial G p

def continuation (δ : ℝ) (G : CField) (p : CPoint) : ℂ :=
  G (0,p.2) + primitive (dampedSlope δ G) p

theorem regular_dampedSlope {T δ} (hδ : 0 < δ) (hδT : 2*δ < T)
    {Ω} (hΩ : IsOpen Ω) {G} (hG : Regular (Iio T) Ω G) :
    Regular univ Ω (dampedSlope δ G) := by
  have hD := hG.radial isOpen_Iio hΩ
  constructor
  · intro p hp
    by_cases ht : p.1 < T
    · exact (((ofRealCLM.contDiff.comp (ReferencePath.slopeCutoff_smooth δ)).comp
        contDiff_fst).contDiffAt.mul
          (hD.smooth.contDiffAt ((isOpen_Iio.prod hΩ).mem_nhds ⟨ht,hp.2⟩))).contDiffWithinAt
    · have hA : 2*δ < p.1 := hδT.trans_le (le_of_not_gt ht)
      exact (contDiffAt_const.congr_of_eventuallyEq (show dampedSlope δ G =ᶠ[𝓝 p] (fun _ => 0) by
          filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hA)] with q hq
          simp [dampedSlope,ReferencePath.slopeCutoff_zero hδ hq.le,ofReal_zero,zero_mul])).contDiffWithinAt
  · intro x _
    by_cases ht : x < T
    · change DifferentiableOn ℂ (fun z => (ReferencePath.slopeCutoff δ x : ℂ) * radial G (x,z)) Ω
      exact (differentiableOn_const _).mul (hD.holomorphic x ht)
    · simp [dampedSlope, ReferencePath.slopeCutoff_zero hδ (hδT.le.trans (le_of_not_gt ht)), ReferencePath.slopeCutoff_zero, le_of_not_gt, differentiableOn_const]

theorem regular_continuation {T δ} (hT : 0 < T) (hδ : 0 < δ) (hδT : 2*δ < T)
    {Ω} (hΩ : IsOpen Ω) {G} (hG : Regular (Iio T) Ω G) :
    Regular univ Ω (continuation δ G) := (show Regular univ Ω (fun p => G (0,p.2)) by
      constructor
      · exact hG.smooth.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
          (fun _ hp => ⟨hT,hp.2⟩)
      · intro _ _
        exact hG.holomorphic 0 hT).add ((regular_dampedSlope hδ hδT hΩ hG).primitive isOpen_univ hΩ (by intros; trivial))

theorem continuation_eq_initial {T δ} (_ : 0 < T) (hδ : 0 < δ) (hδT : 2*δ < T)
    {Ω} (hΩ : IsOpen Ω) {G} (hG : Regular (Iio T) Ω G)
    {p} (hp : p.2 ∈ Ω) (hx : p.1 ≤ δ) : continuation δ G p = G p := by
  change G (0,p.2) + _ = _
  rw [show primitive (dampedSlope δ G) p = G p-G (0,p.2) from (integral_eq_sub_of_hasDerivAt (show ∀ t ∈ uIcc 0 p.1,
      HasDerivAt (fun x => G (x,p.2)) (dampedSlope δ G (t,p.2)) t by
      intro t ht
      have htδ : t ≤ δ := (mem_uIcc.1 ht).elim (·.2.trans hx) (·.2.trans hδ.le)
      have htT : t < T := by linarith
      simpa [dampedSlope,ReferencePath.slopeCutoff_one hδ htδ,ofReal_one,one_mul] using
        radial_hasDerivAt isOpen_Iio hΩ hG.smooth (p := (t,p.2)) ⟨htT,hp⟩) ((slice_continuous hΩ (regular_dampedSlope hδ hδT hΩ hG).smooth hp).intervalIntegrable 0 p.1))]
  ring

def controlled (T κ : ℝ) (G : CField) (p : CPoint) : ℂ :=
  G (0,p.2) + primitive (fun q => (StressActivation.damping T κ q.1 : ℂ) * radial G q) p

theorem regular_controlled T κ {Ω} (hΩ : IsOpen Ω)
    {G} (hG : Regular univ Ω G) : Regular univ Ω (controlled T κ G) := by
  have hD := (regular_radius (StressActivation.damping_smooth T κ).contDiffOn).mul
    (hG.radial isOpen_univ hΩ)
  exact (show Regular univ Ω (fun p => G (0,p.2)) by
      constructor
      · exact hG.smooth.comp (contDiff_const.prodMk contDiff_snd).contDiffOn (fun _ hp => ⟨trivial,hp.2⟩)
      · intro _ _
        exact hG.holomorphic 0 (mem_univ _)).add (hD.primitive isOpen_univ hΩ (by intros; trivial))

theorem controlled_eq_initial {T} (hT : 0 < T) κ {Ω} (hΩ : IsOpen Ω)
    {G} (hG : Regular univ Ω G) {p} (hp : p.2 ∈ Ω) (hx : p.1 ≤ 0) :
    controlled T κ G p = G p := by
  change G (0,p.2) + _ = _
  unfold primitive
  rw [(integral_eq_sub_of_hasDerivAt (show ∀ t ∈ uIcc 0 p.1, HasDerivAt (fun x => G (x,p.2))
      ((StressActivation.damping T κ t : ℂ) * radial G (t,p.2)) t by
      intro t ht
      simpa [StressActivation.damping,StressActivation.activation_zero hT κ ((show t ∈ Icc p.1 0 by simpa [uIcc_of_ge hx] using ht).2 : t ≤ 0),sub_zero,
        ofReal_one,one_mul] using
        radial_hasDerivAt isOpen_univ hΩ hG.smooth (p := (t,p.2)) ⟨trivial,hp⟩) ((slice_continuous hΩ ((regular_radius (StressActivation.damping_smooth T κ).contDiffOn).mul
            (hG.radial isOpen_univ hΩ)).smooth hp).intervalIntegrable 0 p.1))]
  ring

theorem radial_ofReal {S} (hS : IsOpen S) {G} {g : ProfileHistories.Field}
    {x η} (hx : x ∈ S) (hg : ContDiffAt ℝ ∞ g (x,η))
    (heq : ∀ y ∈ S, G (y,(η : ℂ)) = (g (y,η) : ℂ)) :
    radial G (x,(η : ℂ)) = (ProfileHistories.radialPartial g (x,η) : ℂ) := (show (fun y => G (y,(η : ℂ))) =ᶠ[𝓝 x] (fun y => (g (y,η) : ℂ)) by
      filter_upwards [hS.mem_nhds hx] with y hy
      exact heq y hy).deriv_eq.trans (ReferenceJetBounds.radial_deriv hg).ofReal_comp.deriv

theorem continuation_ofReal {T δ} (hT : 0 < T) (hδ : 0 < δ) (hδT : 2*δ < T)
    {J} (hJ : IsOpen J) {G} {g : ProfileHistories.Field}
    (hg : ContDiffOn ℝ ∞ g (Iio T ×ˢ J))
    (heq : ∀ x < T, ∀ η ∈ J, G (x,(η : ℂ)) = (g (x,η) : ℂ))
    x {η} (hη : η ∈ J) :
    continuation δ G (x,(η : ℂ)) = (ReferencePath.continuation δ g (x,η) : ℂ) := by
  simp [continuation,ReferencePath.continuation,ProfileHistories.primitive,ofReal_add]
  rw [heq 0 hT η hη]
  congr 1
  calc
    _ = ∫ y in (0 : ℝ)..x, (ReferencePath.dampedSlope δ g (y,η) : ℂ) :=
      integral_congr (fun y _ => (fun y ↦ show dampedSlope δ G (y,(η : ℂ)) = (ReferencePath.dampedSlope δ g (y,η) : ℂ) by
          by_cases hy : y < T
          · have hd := radial_ofReal isOpen_Iio hy
              (hg.contDiffAt ((isOpen_Iio.prod hJ).mem_nhds ⟨hy,hη⟩)) (fun z hz => heq z hz η hη)
            simp [dampedSlope,ReferencePath.dampedSlope,hd,ofReal_mul]
          · have hz := ReferencePath.slopeCutoff_zero hδ (hδT.le.trans (le_of_not_gt hy))
            simp [dampedSlope,ReferencePath.dampedSlope,hz,ofReal_zero,zero_mul]) y)
    _ = _ := intervalIntegral.integral_ofReal

theorem controlled_ofReal T κ {J} (hJ : IsOpen J)
    {G} {g : ProfileHistories.Field} (hg : ContDiffOn ℝ ∞ g (univ ×ˢ J))
    (heq : ∀ x η, η ∈ J → G (x,(η : ℂ)) = (g (x,η) : ℂ))
    x {η} (hη : η ∈ J) :
    controlled T κ G (x,(η : ℂ)) = (StressActivation.controlled T κ g (x,η) : ℂ) := by
  have hD (y : ℝ) : radial G (y,(η : ℂ)) = (ProfileHistories.radialPartial g (y,η) : ℂ) :=
    radial_ofReal isOpen_univ (mem_univ _)
      (hg.contDiffAt ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _,hη⟩)) (fun z _ => heq z η hη)
  simp [controlled,StressActivation.controlled,ProfileHistories.primitive,ofReal_add]
  rw [heq 0 η hη]
  congr 1
  calc
    _ = ∫ y in (0 : ℝ)..x,
        ((StressActivation.damping T κ y * ProfileHistories.radialPartial g (y,η) : ℝ) : ℂ) := by
      apply integral_congr
      intro y _
      change (StressActivation.damping T κ y : ℂ) * radial G (y,(η : ℂ)) =
        ((StressActivation.damping T κ y * ProfileHistories.radialPartial g (y,η) : ℝ) : ℂ)
      rw [hD y,ofReal_mul]
    _ = _ := intervalIntegral.integral_ofReal

def logPoint (N : ReferencePath.Input) (p : CPoint) : CPoint := (N.logTime p.1,p.2)
def expPoint (N : ReferencePath.Input) (p : CPoint) : CPoint := (N.endpoint*Real.exp p.1,p.2)

theorem logPoint_smoothAt N {p} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (logPoint N) p := ((contDiffAt_fst.div_const _ : ContDiffAt ℝ ∞ (fun q => q.1 / N.endpoint) p).log (div_pos hp N.endpoint_pos).ne').prodMk contDiffAt_snd

theorem expPoint_smooth N : ContDiff ℝ ∞ (expPoint N) :=
  (contDiff_const.mul contDiff_fst.exp).prodMk contDiff_snd

theorem expPoint_logPoint N {p} (hp : 0 < p.1) :
    expPoint N (logPoint N p) = p := by
  apply Prod.ext
  · change N.endpoint * Real.exp (Real.log (p.1/N.endpoint)) = p.1
    rw [Real.exp_log (div_pos hp N.endpoint_pos),mul_div_cancel₀ _ N.endpoint_pos.ne']
  · rfl

def attach (N : ReferencePath.Input) (F G : CField) (p : CPoint) : ℂ :=
  if p.1 ≤ N.endpoint then F p else G (logPoint N p)

theorem regular_attach N {R} (hR : 0 < R) (hXR : N.endpoint < R)
    {Ω} (hΩ : IsOpen Ω) {F G}
    (hF : Regular (Ioo (-R) R) Ω F) (hG : Regular univ Ω G)
    (heq : ∀ p, 0 < p.1 → p.1 ≤ N.endpoint → p.2 ∈ Ω → G (logPoint N p) = F p) :
    Regular (Ioi (-R)) Ω (attach N F G) := by
  constructor
  · intro p hp
    by_cases hx : 0 < p.1
    · have hb : ContDiffAt ℝ ∞ G (logPoint N p) :=
        hG.smooth.contDiffAt ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _,hp.2⟩)
      have hB : attach N F G =ᶠ[𝓝 p] (fun q => G (logPoint N q)) := by
        filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hx),
          continuousAt_snd.eventually (hΩ.mem_nhds hp.2)] with q hq hz
        exact (fun N {F G : CField} {Ω : Set ℂ}
      (heq : ∀ p : CPoint, 0 < p.1 → p.1 ≤ N.endpoint → p.2 ∈ Ω → G (logPoint N p) = F p)
      {p : CPoint} (hp : 0 < p.1) (hz : p.2 ∈ Ω) ↦ show attach N F G p = G (logPoint N p) by
            by_cases hx : p.1 ≤ N.endpoint
            · exact (ite_eq_left hx).trans (heq p hp hx hz).symm
            · exact ite_eq_right hx) N heq hq hz
      exact ((hb.comp p (logPoint_smoothAt N hx)).congr_of_eventuallyEq hB).contDiffWithinAt
    · have hA : p.1 < N.endpoint := (le_of_not_gt hx).trans_lt N.endpoint_pos
      exact ((hF.smooth.contDiffAt ((isOpen_Ioo.prod hΩ).mem_nhds
          ⟨⟨hp.1,lt_of_le_of_lt (le_of_not_gt hx) hR⟩,hp.2⟩) : ContDiffAt ℝ ∞ F p).congr_of_eventuallyEq (show attach N F G =ᶠ[𝓝 p] F by
          filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hA)] with q hq
          exact ite_eq_left hq.le)).contDiffWithinAt
  · intro x hx
    by_cases hxe : x ≤ N.endpoint
    · have hf := hF.holomorphic x ⟨hx,hxe.trans_lt hXR⟩
      simpa [attach,ite_eq_left hxe] using hf
    · have hg := hG.holomorphic (N.logTime x) (mem_univ _)
      simpa [attach,ite_eq_right hxe,logPoint] using hg

/-- An explicit natural extension, including the positivity neighborhood
needed by the logarithm. It is constructed from the coefficient series below. -/
structure NaturalExtension (N : ReferencePath.Input) (Ω : Set ℂ) (R : ℝ) where
  radius_pos : 0 < R
  endpoint_lt : N.endpoint < R
  f : CField
  U : CField
  f_regular : Regular (Ioo (-R) R) Ω f
  U_regular : Regular (Ioo (-R) R) Ω U
  f_real : ∀ x η : ℝ, f (x,(η : ℂ)) = (N.f (x,η) : ℂ)
  U_real : ∀ x η : ℝ, U (x,(η : ℂ)) = (N.U (x,η) : ℂ)
  exp_mem : ∀ t < ReferencePath.rampLimit, N.endpoint*Real.exp t ∈ Ioo (-R) R
  right_half : ∀ t < ReferencePath.rampLimit, ∀ z ∈ Ω, 0 < (f (N.endpoint*Real.exp t,z)).re
  initial_half : ∀ x ∈ Icc (0 : ℝ) N.endpoint, ∀ z ∈ Ω, 0 < (f (x,z)).re

namespace NaturalExtension

variable {N : ReferencePath.Input} {Ω : Set ℂ} {R : ℝ} (E : NaturalExtension N Ω R)

def logF : CField := fun p => log (E.f (expPoint N p))
def logU : CField := fun p => E.U (expPoint N p)

theorem logF_regular : Regular (Iio ReferencePath.rampLimit) Ω E.logF := (show Regular (Iio ReferencePath.rampLimit) Ω (fun p => E.f (expPoint N p)) by
      constructor
      · exact E.f_regular.smooth.comp (expPoint_smooth N).contDiffOn
          (fun p hp => ⟨E.exp_mem p.1 hp.1,hp.2⟩)
      · intro t ht
        exact E.f_regular.holomorphic _ (E.exp_mem t ht)).clog (fun p hp => Or.inl (E.right_half p.1 hp.1 p.2 hp.2))

theorem logU_regular : Regular (Iio ReferencePath.rampLimit) Ω E.logU := by
  constructor
  · exact E.U_regular.smooth.comp (expPoint_smooth N).contDiffOn
      (fun p hp => ⟨E.exp_mem p.1 hp.1,hp.2⟩)
  · intro t ht
    exact E.U_regular.holomorphic _ (E.exp_mem t ht)

theorem logF_real {t η} (ht : t < ReferencePath.rampLimit)
    (hη : η ∈ ReferencePath.parameterInterval) :
    E.logF (t,(η : ℂ)) = (N.logF (t,η) : ℂ) := by
  change log (E.f (N.endpoint*Real.exp t,(η : ℂ))) = _
  rw [E.f_real]
  exact (ofReal_log (N.fromLog_f_pos (p := (t,η)) ⟨ht,hη⟩).le).symm

theorem logU_real (t η : ℝ) : E.logU (t,(η : ℂ)) = (N.logU (t,η) : ℂ) := E.U_real _ _

def refLog (δ : ℝ) : CField := continuation δ E.logF
def refAxial (δ : ℝ) : CField := continuation δ E.logU
def actLog (T κ δ : ℝ) : CField := controlled T κ (E.refLog δ)
def actAxial (T κ δ : ℝ) : CField := controlled T κ (E.refAxial δ)
def actF (T κ δ : ℝ) : CField := attach N E.f (fun p => exp (E.actLog T κ δ p))
def actU (T κ δ : ℝ) : CField := attach N E.U (E.actAxial T κ δ)

theorem refLog_regular (hΩ : IsOpen Ω) {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit) :
    Regular univ Ω (E.refLog δ) :=
  regular_continuation ReferencePath.rampLimit_pos hδ hδT hΩ E.logF_regular

theorem refAxial_regular (hΩ : IsOpen Ω) {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit) :
    Regular univ Ω (E.refAxial δ) :=
  regular_continuation ReferencePath.rampLimit_pos hδ hδT hΩ E.logU_regular

theorem refLog_initial (hΩ : IsOpen Ω) {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    {p} (hp : p.2 ∈ Ω) (ht : p.1 ≤ 0) : E.refLog δ p = E.logF p :=
  continuation_eq_initial ReferencePath.rampLimit_pos hδ hδT hΩ E.logF_regular hp (ht.trans hδ.le)

theorem refAxial_initial (hΩ : IsOpen Ω) {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    {p} (hp : p.2 ∈ Ω) (ht : p.1 ≤ 0) : E.refAxial δ p = E.logU p :=
  continuation_eq_initial ReferencePath.rampLimit_pos hδ hδT hΩ E.logU_regular hp (ht.trans hδ.le)

theorem angular_attach_regular (hΩ : IsOpen Ω) {G} (hG : Regular univ Ω G)
    (hinit : ∀ p, p.2 ∈ Ω → p.1 ≤ 0 → G p = E.logF p) :
    Regular (Ioi (-R)) Ω (attach N E.f (fun p => exp (G p))) := by
  apply regular_attach N E.radius_pos E.endpoint_lt hΩ E.f_regular hG.cexp
  intro p hp hxe hz
  have ht : N.logTime p.1 ≤ 0 := (N.logTime_le_iff hp).2 (by simpa [Real.exp_zero,mul_one] using hxe)
  rw [hinit (logPoint N p) hz ht]
  change exp (log (E.f (expPoint N (logPoint N p)))) = E.f p
  rw [expPoint_logPoint N hp]
  apply exp_log
  have hA := E.right_half (N.logTime p.1) (ht.trans_lt ReferencePath.rampLimit_pos) p.2 hz
  have he : (N.endpoint*Real.exp (N.logTime p.1),p.2) = p := expPoint_logPoint N hp
  rw [he] at hA
  intro hn
  simp [hn,zero_re,lt_self_iff_false] at hA

theorem axial_attach_regular (hΩ : IsOpen Ω) {G} (hG : Regular univ Ω G)
    (hinit : ∀ p, p.2 ∈ Ω → p.1 ≤ 0 → G p = E.logU p) :
    Regular (Ioi (-R)) Ω (attach N E.U G) := by
  apply regular_attach N E.radius_pos E.endpoint_lt hΩ E.U_regular hG
  intro p hp hxe hz
  rw [hinit (logPoint N p) hz ((N.logTime_le_iff hp).2 (by simpa [Real.exp_zero,mul_one] using hxe) : N.logTime p.1 ≤ 0)]
  change E.U (expPoint N (logPoint N p)) = E.U p
  rw [expPoint_logPoint N hp]

theorem actF_regular (hΩ : IsOpen Ω) {T δ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2*δ < ReferencePath.rampLimit) κ : Regular (Ioi (-R)) Ω (E.actF T κ δ) := by
  apply E.angular_attach_regular hΩ (regular_controlled T κ hΩ (E.refLog_regular hΩ hδ hδT))
  intro p hp ht
  exact (controlled_eq_initial hT κ hΩ (E.refLog_regular hΩ hδ hδT) hp ht).trans
    (E.refLog_initial hΩ hδ hδT hp ht)

theorem actU_regular (hΩ : IsOpen Ω) {T δ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2*δ < ReferencePath.rampLimit) κ : Regular (Ioi (-R)) Ω (E.actU T κ δ) := by
  apply E.axial_attach_regular hΩ (regular_controlled T κ hΩ (E.refAxial_regular hΩ hδ hδT))
  intro p hp ht
  exact (controlled_eq_initial hT κ hΩ (E.refAxial_regular hΩ hδ hδT) hp ht).trans
    (E.refAxial_initial hΩ hδ hδT hp ht)

theorem refLog_real {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    x {η} (hη : η ∈ ReferencePath.parameterInterval) :
    E.refLog δ (x,(η : ℂ)) = (StressActivation.FromReference.refLog N δ (x,η) : ℂ) :=
  continuation_ofReal ReferencePath.rampLimit_pos hδ hδT ReferencePath.parameterInterval_open
    N.logF_smooth (fun _ ht _ hη => E.logF_real ht hη) x hη

theorem refAxial_real {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    x {η} (hη : η ∈ ReferencePath.parameterInterval) :
    E.refAxial δ (x,(η : ℂ)) = (StressActivation.FromReference.refAxial N δ (x,η) : ℂ) :=
  continuation_ofReal ReferencePath.rampLimit_pos hδ hδT ReferencePath.parameterInterval_open
    N.logU_smooth (fun _ _ _ _ => E.logU_real _ _) x hη

theorem actLog_real {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    T κ x {η} (hη : η ∈ ReferencePath.parameterInterval) :
    E.actLog T κ δ (x,(η : ℂ)) =
      (StressActivation.controlled T κ (StressActivation.FromReference.refLog N δ) (x,η) : ℂ) :=
  controlled_ofReal T κ ReferencePath.parameterInterval_open
    (StressActivation.FromReference.refLog_smooth N hδ hδT)
    (fun x _ hη => E.refLog_real hδ hδT x hη) x hη

theorem actAxial_real {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    T κ x {η} (hη : η ∈ ReferencePath.parameterInterval) :
    E.actAxial T κ δ (x,(η : ℂ)) =
      (StressActivation.controlled T κ (StressActivation.FromReference.refAxial N δ) (x,η) : ℂ) :=
  controlled_ofReal T κ ReferencePath.parameterInterval_open
    (StressActivation.FromReference.refAxial_smooth N hδ hδT)
    (fun x _ hη => E.refAxial_real hδ hδT x hη) x hη

theorem actF_real {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    T κ x {η} (hη : η ∈ ReferencePath.parameterInterval) :
    E.actF T κ δ (x,(η : ℂ)) = (StressActivation.FromReference.f N T κ δ (x,η) : ℂ) := by
  by_cases hx : x ≤ N.endpoint
  · simp only [actF,attach,ite_eq_left hx,StressActivation.FromReference.f,ReferencePath.Input.refF,E.f_real]
  · simp only [actF,attach,ite_eq_right hx,StressActivation.FromReference.f,logPoint,StressActivation.activatedAngular]
    rw [E.actLog_real hδ hδT T κ _ hη,ofReal_exp]

theorem actU_real {δ} (hδ : 0 < δ) (hδT : 2*δ < ReferencePath.rampLimit)
    T κ x {η} (hη : η ∈ ReferencePath.parameterInterval) :
    E.actU T κ δ (x,(η : ℂ)) = (StressActivation.FromReference.U N T κ δ (x,η) : ℂ) := by
  by_cases hx : x ≤ N.endpoint
  · simp [actU,attach,ite_eq_left hx,StressActivation.FromReference.U,ReferencePath.Input.refU,E.U_real]
  · simp_all [actU, attach, ite_eq_right hx, StressActivation.FromReference.U, logPoint, ite_eq_right, E.actAxial_real]

end NaturalExtension

open NaturalAxisCoefficients NaturalEntrance

def parameterWindow : AxisCoefficientSpace.Window where
  left := -21/20
  right := 21/20
  nondegenerate := by norm_num

theorem parameterWindow_subset {η} (hη : η ∈ parameterWindow.interval) :
    η ∈ window.interval ∧ η ∈ ReferencePath.parameterInterval := by
  change -21/20 ≤ η ∧ η ≤ 21/20 at hη
  change (-11/10 ≤ η ∧ η ≤ 11/10) ∧ (-11/10 < η ∧ η < 11/10)
  constructor <;> constructor <;> linarith [hη.1,hη.2]

theorem parameterTube_open J δ :
    IsOpen (AxisHolomorphic.parameterTube J δ) := by
  apply isOpen_iff_mem_nhds.2
  rintro z ⟨η,hη,hz⟩
  apply mem_of_superset (isOpen_ball.mem_nhds hz)
  intro w hw
  exact ⟨η,hη,hw⟩

section NaturalConstruction

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
variable (F : CoefficientProfile d Λ C)

def naturalF (p : CPoint) : ℂ :=
  (exp ((Λ : ℂ) * axisPhase h j σ p.2) / (C : ℂ)) *
    AxisHolomorphic.complexProfile window d.coefficients.epsilon F.coefficients.1 0 (Λ*p.1) p.2

def naturalU (p : CPoint) : ℂ :=
  complexU j p.2 + (1/(Λ : ℂ)) *
    AxisHolomorphic.complexProfile window d.coefficients.epsilon F.coefficients.2 0 (Λ*p.1) p.2

theorem naturalF_real (x η : ℝ) : naturalF F (x,(η : ℂ)) = (F.family.f (x,η) : ℂ) := by
  rw [F.f_eq]
  simp [naturalF,axisPhase_ofReal,AxisHolomorphic.complexProfile_zero_ofReal]
  change _ = ((realAmplitude h j σ Λ C η *
    AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1 (Λ*x,η) : ℝ) : ℂ)
  simp [realAmplitude,ofReal_mul,ofReal_div,ofReal_exp]

theorem naturalU_real (x η : ℝ) : naturalU F (x,(η : ℂ)) = (F.family.U (x,η) : ℂ) := by
  rw [F.U_eq]
  simp [naturalU,AxisHolomorphic.complexProfile_zero_ofReal]
  change _ = ((NaturalAxisData.U j η + (1/Λ) *
    AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.2 (Λ*x,η) : ℝ) : ℂ)
  simp [complexU,NaturalAxisData.U,ofReal_add,ofReal_mul,ofReal_div,
    ofReal_one,ofReal_ofNat]

theorem scaled_radius_mem (hΛ : 0 < Λ) {x} (hx : x ∈ Ioo (-(5/Λ)) (5/Λ)) :
    Λ*x ∈ Ioo (-5 : ℝ) 5 := by
  constructor
  · have ht := (mul_lt_mul_of_pos_left hx.1 hΛ)
    rwa [(show Λ * (-(5/Λ)) = -5 by field_simp)] at ht
  · grind [mul_div_cancel₀ 5 hΛ.ne', mul_lt_mul_of_pos_left, mul_div_cancel₀]

theorem coefficient_regular (hΛ : 0 < Λ) {Ω}
    (hΩ : Ω ⊆ AxisHolomorphic.parameterStrip window (d.coefficients.epsilon*(1-(1/2 : ℝ))))
    A :
    Regular (Ioo (-(5/Λ)) (5/Λ)) Ω
      (fun p => AxisHolomorphic.complexProfile window d.coefficients.epsilon A 0 (Λ*p.1) p.2) := by
  constructor
  · have hb : ContDiffOn ℝ ∞
        (fun p => AxisHolomorphic.complexProfile window d.coefficients.epsilon A 0 p.1 p.2)
        (Ioo (-5 : ℝ) 5 ×ˢ AxisHolomorphic.parameterStrip window (d.coefficients.epsilon*(1-(1/2 : ℝ)))) :=
      AxisHolomorphicJoint.complexProfile_joint_smooth window d.coefficients.epsilon_pos
      (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (5 : ℝ)/20 < 1/2)
      (by norm_num : (1/2 : ℝ) < 1) A 0
    simpa [Function.comp_def] using (hb.comp (((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn : ContDiffOn ℝ ∞ (fun p => (Λ*p.1,p.2))
        (Ioo (-(5/Λ)) (5/Λ) ×ˢ Ω)) (fun p hp => ⟨scaled_radius_mem hΛ hp.1,hΩ hp.2⟩))
  · intro x hx
    exact ((AxisHolomorphic.complexProfile_analytic window d.coefficients.epsilon_pos
      (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (5 : ℝ)/20 < 1/2)
      (by norm_num : (1/2 : ℝ) < 1) A 0 (abs_lt.2 (scaled_radius_mem hΛ hx)).le).mono hΩ).differentiableOn

theorem naturalF_regular (hΛ : 0 < Λ) {Ω}
    (hstrip : Ω ⊆ AxisHolomorphic.parameterStrip window (d.coefficients.epsilon*(1-(1/2 : ℝ))))
    (hphase : Ω ⊆ d.compactSet) : Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalF F) := by
  exact (regular_parameter (show AnalyticOnNhd ℂ (fun z => exp ((Λ : ℂ)*axisPhase h j σ z)/(C : ℂ)) Ω by
      intro z hz
      have hp : AnalyticAt ℂ ((Λ : ℂ)*axisPhase h j σ ·) z :=
        analyticAt_const.mul (d.phase_analytic z (hphase hz))
      simpa [div_eq_mul_inv, Function.comp_def] using hp.cexp.fun_mul (analyticAt_const (v := (C : ℂ)⁻¹)))).mul (coefficient_regular hΛ hstrip F.coefficients.1)

theorem naturalU_regular (hΛ : 0 < Λ) {Ω}
    (hstrip : Ω ⊆ AxisHolomorphic.parameterStrip window (d.coefficients.epsilon*(1-(1/2 : ℝ)))) :
    Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalU F) := (regular_parameter (show AnalyticOnNhd ℂ (complexU j) Ω by
      intro z _
      unfold complexU
      fun_prop)).add
    (((fun (S : Set ℝ) (Ω : Set ℂ) (c : ℂ) ↦ ((⟨contDiffOn_const, fun _ _ => differentiableOn_const c⟩) : Regular S Ω (fun _ => c))) _ _ (1/(Λ : ℂ))).mul (coefficient_regular hΛ hstrip F.coefficients.2))

theorem exists_preliminary_tube (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ) :
    ∃ Ω, IsOpen Ω ∧
      (∀ η ∈ parameterWindow.interval, (η : ℂ) ∈ Ω) ∧
      Ω ⊆ AxisHolomorphic.parameterStrip window (d.coefficients.epsilon*(1-(1/2 : ℝ))) ∧
      Ω ⊆ d.compactSet ∧ Ω ⊆ regularSet h j σ := by
  obtain ⟨δ,hδ,hA⟩ := AxisHolomorphic.exists_parameterTube_subset window parameterWindow
    (by norm_num [window,parameterWindow]) (by norm_num [window,parameterWindow])
      (mul_pos d.coefficients.epsilon_pos (by norm_num : 0 < 1-(1/2 : ℝ)))
  let r := min δ d.radius
  refine ⟨AxisHolomorphic.parameterTube parameterWindow r ∩ regularSet h j σ,
    (parameterTube_open _ _).inter (regularSet_open _ _ _), ?_, ?_, ?_, inter_subset_right⟩
  · intro η hη
    exact ⟨AxisHolomorphic.parameterTube_contains_real parameterWindow (lt_min hδ d.radius_pos : 0 < r) hη,
      real_mem_regularSet hsmall hσ (parameterWindow_subset hη).1⟩
  · rintro z ⟨⟨η,hη,hz⟩,_⟩
    exact hA ⟨η,hη,hz.trans_le (min_le_left _ _)⟩
  · rintro z ⟨⟨η,hη,hz⟩,_⟩
    exact d.covers η (parameterWindow_subset hη).1 (hz.le.trans (min_le_right _ _))

/-- Compact real positivity produces a single complex tube, uniformly over
the whole natural radial interval used by REF. -/
theorem exists_positive_natural_tube (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) :
    ∃ δ, 0 < δ ∧
      let Ω := AxisHolomorphic.parameterTube parameterWindow δ
      IsOpen Ω ∧ Ω ⊆ regularSet h j σ ∧
      Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalF F) ∧
      Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalU F) ∧
      ∀ x ∈ Icc (0 : ℝ) ((41/10)/Λ), ∀ z ∈ Ω, 0 < (naturalF F (x,z)).re := by
  obtain ⟨Ω,hΩ,hG,hA,hD,hH⟩ := exists_preliminary_tube (d := d) hsmall hσ
  have hf := naturalF_regular F hΛ hA hD
  let S : Set ℝ := Ioo (-(5/Λ)) (5/Λ)
  let O : Set CPoint := {p | p ∈ S ×ˢ Ω ∧ 0 < (naturalF F p).re}
  let K : Set CPoint := Icc (0 : ℝ) ((41/10)/Λ) ×ˢ (ofReal '' parameterWindow.interval)
  obtain ⟨δ,hδ,hδO⟩ := (isCompact_Icc.prod (isCompact_Icc.image continuous_ofReal) : IsCompact K).exists_cthickening_subset_open (show IsOpen O by
      apply isOpen_iff_mem_nhds.2
      intro p hp
      have hC := (isOpen_Ioo.prod hΩ).mem_nhds hp.1
      filter_upwards [hC,((continuous_re.continuousAt.comp (hf.smooth.contDiffAt hC).continuousAt).eventually
          (Ioi_mem_nhds hp.2))] with q hq hF
      exact ⟨hq,hF⟩) (show K ⊆ O by
      rintro ⟨x,z⟩ ⟨hx,η,hη,rfl⟩
      refine ⟨⟨(show ∀ x ∈ Icc (0 : ℝ) ((41/10)/Λ), x ∈ S by
          intro x hx
          constructor
          · exact lt_of_lt_of_le (neg_neg_of_pos (div_pos (by norm_num) hΛ)) hx.1
          · exact hx.2.trans_lt ((div_lt_div_iff_of_pos_right hΛ).2 (by norm_num))) x hx,hG η hη⟩,?_⟩
      rw [naturalF_real,ofReal_re]
      have hY0 : 0 ≤ Λ*x := mul_nonneg hΛ.le hx.1
      have hY1 : Λ*x ≤ 41/10 := by grind [mul_div_cancel₀ (41/10) hΛ.ne', mul_div_cancel₀, mul_le_mul_of_nonneg_left]
      exact F.family.positive (x,η) (show (x,η) ∈ NaturalProfile.domain Λ by
          change (-20 < Λ*x ∧ Λ*x < 20) ∧ η ∈ ReferencePath.parameterInterval
          exact ⟨⟨by linarith,by linarith⟩,(parameterWindow_subset hη).2⟩) hY0 hY1)
  have hE (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ((41/10)/Λ))
      {z : ℂ} (hz : z ∈ AxisHolomorphic.parameterTube parameterWindow δ) : (x,z) ∈ O := by
    rcases hz with ⟨η,hη,hz⟩
    apply hδO
    apply closedBall_subset_cthickening
      (show (x,(η : ℂ)) ∈ K from ⟨hx,mem_image_of_mem ofReal hη⟩) δ
    change dist (x,z) (x,(η : ℂ)) ≤ δ
    simpa [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)] using hz.le
  have hB : AxisHolomorphic.parameterTube parameterWindow δ ⊆ Ω := by
    intro z hz
    exact (hE 0 ⟨le_rfl,by positivity⟩ hz).1.2
  refine ⟨δ,hδ,parameterTube_open _ _,hB.trans hH,hf.mono Subset.rfl hB,
    (naturalU_regular F hΛ hA).mono Subset.rfl hB,?_⟩
  intro x hx z hz
  exact (hE x hx hz).2

theorem natural_log_radius (hΛ : 0 < Λ) {t} (ht : t < ReferencePath.rampLimit) :
    0 < (4/Λ)*Real.exp t ∧ (4/Λ)*Real.exp t < (41/10)/Λ := by
  have he : Real.exp t < 41/40 := by grind [ReferencePath.rampLimit, Real.exp_log, Real.exp_lt_exp]
  constructor
  · positivity
  · rw [div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right hΛ).2 (by linarith)

/-- Construction from the actual coefficient witness. In particular the
natural extension and its common positive neighborhood are not assumptions. -/
theorem exists_natural_extension hΛ (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) :
    ∃ ρ, 0 < ρ ∧ ∃ _ : NaturalExtension (ReferenceJetBounds.referenceInput F hΛ)
      (AxisHolomorphic.parameterTube parameterWindow ρ) (5/Λ),
      AxisHolomorphic.parameterTube parameterWindow ρ ⊆ regularSet h j σ := by
  obtain ⟨ρ,hρ,hC,hB,hf,hu,hA⟩ := exists_positive_natural_tube F hΛ hsmall hσ
  refine ⟨ρ,hρ,{
    radius_pos := div_pos (by norm_num) hΛ
    endpoint_lt := ?_
    f := naturalF F
    U := naturalU F
    f_regular := hf
    U_regular := hu
    f_real := naturalF_real F
    U_real := naturalU_real F
    exp_mem := ?_
    right_half := ?_
    initial_half := ?_ },hB⟩
  · change 4/Λ < 5/Λ
    exact (div_lt_div_iff_of_pos_right hΛ).2 (by norm_num)
  · intro t ht
    have hb := natural_log_radius hΛ ht
    change -(5/Λ) < (4/Λ)*Real.exp t ∧ (4/Λ)*Real.exp t < 5/Λ
    constructor
    · exact (neg_neg_of_pos (div_pos (by norm_num) hΛ)).trans hb.1
    · grind [div_lt_div_iff_of_pos_right]
  · intro t ht z hz
    exact hA _ ⟨(natural_log_radius hΛ ht).1.le,(natural_log_radius hΛ ht).2.le⟩ z hz
  · intro x hx z hz
    exact hA x ⟨hx.1,hx.2.trans (show (ReferenceJetBounds.referenceInput F hΛ).endpoint ≤ (41/10)/Λ by
        change 4/Λ ≤ (41/10)/Λ
        exact (div_le_div_iff_of_pos_right hΛ).2 (by norm_num))⟩ z hz

end NaturalConstruction

theorem scale_half_interval {R} (hR : 0 < R) {x} (hx : x ∈ Ioi (-R))
    {t} (ht : t ∈ Icc (0 : ℝ) 1) : t*x ∈ Ioi (-R) := by
  rcases le_total x 0 with hn | hp
  · have hb : x ≤ t*x := by simpa [one_mul] using mul_le_mul_of_nonpos_right ht.2 hn
    exact hx.trans_le hb
  · exact (neg_neg_of_pos hR).trans_le (mul_nonneg ht.1 hp)

theorem Regular.pow {S} {Ω} {F} (hF : Regular S Ω F) n :
    Regular S Ω (F · ^ n) :=
  ⟨hF.smooth.pow n,fun x hx => (hF.holomorphic x hx).pow n⟩

def pressure (P0 : ℂ → ℂ) (f : CField) (p : CPoint) : ℂ :=
  P0 p.2 + primitive (f · ^ 2) p

theorem primitive_ofReal {F} {g} {η : ℝ}
    (heq : ∀ x, F (x,(η : ℂ)) = (g (x,η) : ℂ)) x :
    primitive F (x,(η : ℂ)) = (ProfileHistories.primitive g (x,η) : ℂ) := by
  unfold primitive ProfileHistories.primitive
  calc
    _ = ∫ t in (0 : ℝ)..x, (g (t,η) : ℂ) := integral_congr (fun t _ => heq t)
    _ = _ := intervalIntegral.integral_ofReal

def signedSquare (F : CField) (p : CPoint) : ℂ := F (p.1^2,p.2)

theorem Regular.signedSquare {R} (hR : 0 < R) {Ω} {F}
    (hF : Regular (Ioi (-R)) Ω F) : Regular univ Ω (signedSquare F) := by
  constructor
  · exact hF.smooth.comp ((contDiff_fst.pow 2).prodMk contDiff_snd).contDiffOn
      (fun p hp => ⟨(neg_neg_of_pos hR).trans_le (sq_nonneg p.1),hp.2⟩)
  · intro r _
    exact hF.holomorphic (r^2) ((neg_neg_of_pos hR).trans_le (sq_nonneg r))

theorem signedSquare_even F z : Function.Even (fun r => signedSquare F (r,z)) := by
  intro r
  simp [signedSquare,neg_sq]

/-- The actual base data on one common complex tube. The constructor below
supplies the pressure extension from its proved defining integral. -/
structure InitialTube (N : ReferencePath.Input) (h : ℝ) (P0 : ℝ → ℝ)
    (R : ℝ) (Ω : Set ℂ) where
  natural : NaturalExtension N Ω R
  isOpen : IsOpen Ω
  real_mem : ∀ η ∈ Icc (-1 : ℝ) 1, (η : ℂ) ∈ Ω
  elliptic_ne_zero : ∀ z ∈ Ω, complexL h z ≠ 0
  pressure0 : ℂ → ℂ
  pressure0_analytic : AnalyticOnNhd ℂ pressure0 Ω
  pressure0_real : ∀ η : ℝ, pressure0 (η : ℂ) = (P0 η : ℂ)

namespace InitialTube

variable {N : ReferencePath.Input} {h R : ℝ} {P0 : ℝ → ℝ} {Ω : Set ℂ}
variable (E : InitialTube N h P0 R Ω)

def f (T κ δ : ℝ) : CField := E.natural.actF T κ δ
def U (T κ δ : ℝ) : CField := E.natural.actU T κ δ
def Ubar (T κ δ : ℝ) : CField := average (E.U T κ δ)
def Pi (T κ δ : ℝ) : CField := pressure E.pressure0 (E.f T κ δ)

theorem regular {T δ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2*δ < ReferencePath.rampLimit) κ :
    Regular (Ioi (-R)) Ω (E.f T κ δ) ∧
    Regular (Ioi (-R)) Ω (E.U T κ δ) ∧
    Regular (Ioi (-R)) Ω (E.Ubar T κ δ) ∧
    Regular (Ioi (-R)) Ω (E.Pi T κ δ) := by
  have hf := E.natural.actF_regular E.isOpen hT hδ hδT κ
  have hu := E.natural.actU_regular E.isOpen hT hδ hδT κ
  exact ⟨hf,hu,hu.average isOpen_Ioi E.isOpen
    (fun _ hx _ ht => scale_half_interval E.natural.radius_pos hx ht),
      (fun {R : ℝ} hR {Ω : Set ℂ} hΩ
      {f : CField} (hf : Regular (Ioi (-R)) Ω f) {P0 : ℂ → ℂ}
      hP0 ↦ (((regular_parameter hP0).add ((hf.pow 2).primitive isOpen_Ioi hΩ
          (fun _ hx _ ht => scale_half_interval hR hx ht))) : Regular (Ioi (-R)) Ω (pressure P0 f))) E.natural.radius_pos E.isOpen hf E.pressure0_analytic⟩

/-- The signed-square pullbacks are smooth and holomorphic through the axis,
and are even in the signed radius. -/
theorem signed_regular {T δ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2*δ < ReferencePath.rampLimit) κ :
    Regular univ Ω (signedSquare (E.f T κ δ)) ∧
    Regular univ Ω (signedSquare (E.U T κ δ)) ∧
    Regular univ Ω (signedSquare (E.Ubar T κ δ)) ∧
    Regular univ Ω (signedSquare (E.Pi T κ δ)) := by
  obtain ⟨hf,hu,hv,hp⟩ := E.regular hT hδ hδT κ
  exact ⟨hf.signedSquare E.natural.radius_pos,hu.signedSquare E.natural.radius_pos,
    hv.signedSquare E.natural.radius_pos,hp.signedSquare E.natural.radius_pos⟩

/-- Agreement includes the literal axis-to-radius average and pressure,
with no independently prescribed moment data. -/
theorem real_profiles {T δ} (hT : 0 < T) hδ
    (hδT : 2*δ < ReferencePath.rampLimit) κ hP0
    x {η} (hη : η ∈ ReferencePath.parameterInterval) :
    let P := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
    E.f T κ δ (x,(η : ℂ)) = (P.f (x,η) : ℂ) ∧
    E.U T κ δ (x,(η : ℂ)) = (P.U (x,η) : ℂ) ∧
    E.Ubar T κ δ (x,(η : ℂ)) = (P.Ubar (x,η) : ℂ) ∧
    E.Pi T κ δ (x,(η : ℂ)) = (P.pressure (x,η) : ℂ) := by
  refine ⟨E.natural.actF_real hδ hδT T κ x hη,
    E.natural.actU_real hδ hδT T κ x hη,?_,?_⟩
  · exact (fun {F : CField} {g : ProfileHistories.Field} {η : ℝ}
   (heq : ∀ x : ℝ, F (x,(η : ℂ)) = (g (x,η) : ℂ)) ↦ show average F (x,(η : ℂ)) = (ProfileHistories.average g (x,η) : ℂ) by
      unfold average ProfileHistories.average
      calc
        _ = ∫ t in (0 : ℝ)..1, (g (t*x,η) : ℂ) := integral_congr (fun t _ => heq (t*x))
        _ = _ := intervalIntegral.integral_ofReal) (E.natural.actU_real hδ hδT T κ · hη)
  · exact (fun {F : CField} {g : ProfileHistories.Field} {η : ℝ}
   (heq : ∀ x : ℝ, F (x,(η : ℂ)) = (g (x,η) : ℂ))
   {P0 : ℂ → ℂ} {p0 : ℝ → ℝ} (hP0 : P0 (η : ℂ) = (p0 η : ℂ)) ↦ show pressure P0 F (x,(η : ℂ)) =
   ((p0 η + ProfileHistories.primitive (g · ^ 2) (x,η) : ℝ) : ℂ) by
      rw [pressure,hP0,ofReal_add]
      congr 1
      apply primitive_ofReal
      intro y
      simp [heq,ofReal_pow]) (E.natural.actF_real hδ hδT T κ · hη) (E.pressure0_real η)

end InitialTube

/-- Actual coefficient profiles and the actual pressure datum construct the
common tube. The width is chosen before the REF and ACT cutoff lengths. -/
theorem exists_initialTube {h j σ Λ C} {g a} {cap}
    (hp : PressureDatum.Admissible g a cap)
    {d : AnalyticInputs h j σ (PressureDatum.pressure g a)}
    (F : CoefficientProfile d Λ C) hΛ
    (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ) :
    ∃ ρ, 0 < ρ ∧ Nonempty (InitialTube (ReferenceJetBounds.referenceInput F hΛ) h
      (PressureDatum.pressure g a) (5/Λ) (AxisHolomorphic.parameterTube parameterWindow ρ)) := by
  obtain ⟨ρ,hρ,E,hA⟩ := exists_natural_extension F hΛ hsmall hσ
  refine ⟨ρ,hρ,⟨{
    natural := E
    isOpen := parameterTube_open _ _
    real_mem := fun η hη => AxisHolomorphic.parameterTube_contains_real parameterWindow hρ ((fun {η : ℝ} hη ↦ show η ∈ parameterWindow.interval by
        change -21/20 ≤ η ∧ η ≤ 21/20
        constructor <;> linarith [hη.1,hη.2]) hη)
    elliptic_ne_zero := fun z hz => (hA hz).1.2
    pressure0 := PressureDatum.complexPressure g a
    pressure0_analytic := (PressureDatum.complexPressure_analytic hp).mono (fun z hz => (hA hz).1.1)
    pressure0_real := PressureDatum.complexPressure_ofReal g a
  }⟩⟩

end NavierStokes.ActivationHolomorphic

end
