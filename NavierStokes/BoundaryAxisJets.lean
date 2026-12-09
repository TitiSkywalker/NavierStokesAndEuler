module

public import NavierStokes.HolomorphicFamily
public import NavierStokes.ParametricEvenDescent
public import NavierStokes.VolterraRegularity
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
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
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import NavierStokes.EvenSmoothDescent
open Real

@[expose] public section

/-!
# Canonical axis jets without a negative squared-radius extension

The squared-radius jets are the iterates of the integral Hadamard operator
on the signed radial variable.  They are genuine right derivatives at the
axis and genuine ordinary derivatives at positive squared radius.
-/

noncomputable section

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff

namespace NavierStokes.BoundaryAxisJets
open scoped Topology ContDiff

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def radialJet (F : ℝ × P → E) (k : ℕ) (r : ℝ) (z : P) : E :=
  EvenSmoothDescent.radialIterate (fun s => F (s, z)) k r

noncomputable def axisJet (F : ℝ × P → E) (k : ℕ) (p : ℝ × P) : E :=
  radialJet F k (sqrt p.1) p.2

omit [CompleteSpace E] in
theorem radialJet_succ (F : ℝ × P → E) k r z :
    radialJet F (k + 1) r z =
      EvenSmoothDescent.radialDerivative (radialJet F k · z) r := congrFun (EvenSmoothDescent.radialIterate_succ (fun s => F (s, z)) k) r

omit [CompleteSpace E] in
theorem radialJet_even {F : ℝ × P → E} {z}
    (he : Function.Even (fun r => F (r, z))) k :
    Function.Even (radialJet F k · z) :=
  EvenSmoothDescent.even_radialIterate he k

omit [CompleteSpace E] in
theorem radialJet_contDiff {F : ℝ × P → E} {z}
    (hf : ContDiff ℝ ∞ (fun r => F (r, z))) k :
    ContDiff ℝ ∞ (radialJet F k · z) :=
  EvenSmoothDescent.contDiff_radialIterate hf k

theorem axisJet_eq_iteratedDerivWithin {F : ℝ × P → E} {z}
    (hf : ContDiff ℝ ∞ (fun r => F (r, z)))
    (he : Function.Even (fun r => F (r, z))) k {X} (hX : 0 ≤ X) :
    axisJet F k (X, z) =
      iteratedDerivWithin k (fun Y => F (sqrt Y, z)) (Ici 0) X :=
  (EvenSmoothDescent.iteratedDerivWithin_descent hf he k hX).symm

theorem axisJet_hasDerivAt_pos {F : ℝ × P → E} {z}
    (hf : ContDiff ℝ ∞ (fun r => F (r, z)))
    (he : Function.Even (fun r => F (r, z))) k {X} (hX : 0 < X) :
    HasDerivAt (fun Y => axisJet F k (Y, z)) (axisJet F (k + 1) (X, z)) X := by
  simp [axisJet, radialJet_succ]
  exact
    (EvenSmoothDescent.hasDerivAt_descent_pos (radialJet_contDiff hf k)
      (radialJet_even he k) hX)

theorem axisJet_eq_iteratedDeriv_pos {F : ℝ × P → E} {z}
    (hf : ContDiff ℝ ∞ (fun r => F (r, z)))
    (he : Function.Even (fun r => F (r, z))) k {X} (hX : 0 < X) :
    axisJet F k (X, z) = iteratedDeriv k (fun Y => F (sqrt Y, z)) X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ← (show (fun Y => axisJet F k (Y, z)) =ᶠ[𝓝 X]
        iteratedDeriv k (fun Y => F (sqrt Y, z)) by
        filter_upwards [isOpen_Ioi.mem_nhds hX] with Y hY
        exact ih hY).deriv_eq]
    exact (axisJet_hasDerivAt_pos hf he k hX).deriv.symm

/-! ## Locality of the genuine Hadamard iterates -/

omit [CompleteSpace E] in
theorem radialJet_congr {R} {F G : ℝ × P → E} {z}
    (hfg : ∀ r ∈ Ioo (-R) R, F (r, z) = G (r, z)) k :
    ∀ r ∈ Ioo (-R) R, radialJet F k r z = radialJet G k r z := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro r hr
    rw [radialJet_succ, radialJet_succ]
    exact (fun {R : ℝ} {f g : ℝ → E} (hfg : EqOn f g (Ioo (-R) R))
        {r : ℝ} (hr : r ∈ Ioo (-R) R) ↦ show EvenSmoothDescent.radialDerivative f r = EvenSmoothDescent.radialDerivative g r by
        unfold EvenSmoothDescent.radialDerivative EvenSmoothDescent.average
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
        exact (show f =ᶠ[𝓝 (t * r)] g by
            filter_upwards [isOpen_Ioo.mem_nhds (show t * r ∈ Ioo (-R) R by
                apply abs_lt.1
                rw [abs_mul, abs_of_nonneg ht'.1]
                exact (mul_le_of_le_one_left (abs_nonneg r) ht'.2).trans_lt (abs_lt.2 hr : |r| < R))] with x hx
            exact hfg hx).iteratedDeriv_eq 2) (fun s hs => ih s hs) hr

/-! ## Genuine joint smoothness of the signed radial pullbacks -/

section Joint

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

noncomputable def radialPartial (F : ℝ × P → E) (p : ℝ × P) : E :=
  deriv (fun r => F (r, p.2)) p.1

noncomputable def reduceFamily (F : ℝ × P → E) (p : ℝ × P) : E :=
  EvenSmoothDescent.radialDerivative (fun r => F (r, p.2)) p.1

omit [CompleteSpace E] [ProperSpace P] in
theorem radialPartial_contDiffOn {U} (hU : IsOpen U) {F : ℝ × P → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (radialPartial F) (univ ×ˢ U) := by
  intro p hp
  exact ((((hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp) : ContDiffAt ℝ ∞ F p).comp (p, p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd) : ContDiffAt ℝ ∞ (fun w => F (w.2, w.1.2)) (p, p.1)).fderiv contDiffAt_fst (by simp) : ContDiffAt ℝ ∞
      (fun q => fderiv ℝ (fun r => F (r, q.2)) q.1) p).clm_apply contDiffAt_const).contDiffWithinAt

omit [CompleteSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] in
theorem reduceFamily_integral (F : ℝ × P → E) p :
    reduceFamily F p = (1 / 2 : ℝ) •
      ∫ t in (0 : ℝ)..1, radialPartial (radialPartial F) (t * p.1, p.2) := by simp [reduceFamily, EvenSmoothDescent.radialDerivative, EvenSmoothDescent.average, radialPartial, iteratedDeriv_succ, iteratedDeriv_zero]

theorem reduceFamily_contDiffOn {U} (hU : IsOpen U) {F : ℝ × P → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (reduceFamily F) (univ ×ˢ U) := by
  let G : (ℝ × P) × ℝ → E := fun w => radialPartial (radialPartial F) (w.2 * w.1.1, w.1.2)
  rw [(funext (reduceFamily_integral F) : reduceFamily F = fun p => (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, G (p, t))]
  exact (ParametricRephase.intervalIntegral_contDiffOn_of_joint G (univ ×ˢ U)
      (isOpen_univ.prod hU) ((radialPartial_contDiffOn hU (radialPartial_contDiffOn hU hF)).comp
          ((contDiffOn_snd.mul contDiffOn_fst.fst).prodMk contDiffOn_fst.snd)
          (fun w hw => ⟨mem_univ _, hw.1.2⟩) : ContDiffOn ℝ ∞ G ((univ ×ˢ U) ×ˢ univ)) 0 1 zero_le_one).const_smul (1 / 2 : ℝ)

theorem radialJet_joint_contDiffOn {U} (hU : IsOpen U) {F : ℝ × P → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) k :
    ContDiffOn ℝ ∞ (fun p => radialJet F k p.1 p.2) (univ ×ˢ U) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    have h := reduceFamily_contDiffOn hU ih
    simp [radialJet_succ]
    exact h

end Joint

/-! ## Holomorphy is preserved by the actual radial derivative -/

section Holomorphic

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- The radial difference quotients converge in the supremum norm on every
compact parameter disk.  The holomorphic limit theorem therefore applies to
the genuine radial derivative. -/
theorem radialPartial_holomorphic {U} (hU : IsOpen U) {F : ℝ × ℂ → B}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hhol : ∀ r, DifferentiableOn ℂ (fun z => F (r, z)) U) r :
    DifferentiableOn ℂ (fun z => radialPartial F (r, z)) U := by
  intro z hz
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hz)
  let σ := ε / 2
  have hA : closedBall z σ ⊆ U :=
    (closedBall_subset_ball (by dsimp [σ]; linarith : σ < ε)).trans hεsub
  let V : ℝ → C(CauchyRestriction.Disk z σ, B) :=
    CompactSmoothFamily.family (closedBall z σ) F
  have hB (s : ℝ) (w : CauchyRestriction.Disk z σ) : V s w = F (s, w) :=
    CompactSmoothFamily.family_apply_of_joint (closedBall z σ) hA F hF.continuousOn
      (mem_univ s) w
  have hd : HasDerivAt V (deriv V r) r :=
    ((contDiff_infty_iff_deriv.1 (contDiffOn_univ.1
        (CompactSmoothFamily.contDiffOn_family_of_joint (closedBall z σ) univ U
          isOpen_univ hU hA F hF) : ContDiff ℝ ∞ V)).1 r).hasDerivAt
  let Q : ℝ → ℂ → B := fun t w => t⁻¹ • (F (r + t, w) - F (r, w))
  exact (((show TendstoUniformlyOn Q (fun w => radialPartial F (r, w)) (𝓝[≠] (0 : ℝ))
      (ball z σ) by
      rw [tendstoUniformlyOn_iff]
      intro δ hδ
      have ht := Metric.tendsto_nhds.1 hd.tendsto_slope_zero δ hδ
      filter_upwards [ht] with t ht
      intro w hw
      let w' : CauchyRestriction.Disk z σ := ⟨w, ball_subset_closedBall hw⟩
      rw [dist_eq_norm]
      apply (show ‖radialPartial F (r, w) - Q t w‖ ≤
          ‖deriv V r - t⁻¹ • (V (r + t) - V r)‖ by
          simpa [ContinuousMap.sub_apply, ContinuousMap.smul_apply, (fun w ↦ show deriv V r w = radialPartial F (r, w) by
              have he := (ContinuousMap.evalCLM ℝ w).hasFDerivAt.comp_hasDerivAt r hd
              change HasDerivAt (V · w) (deriv V r w) r at he
              rw [(funext fun s => hB s w : (V · w) = fun s => F (s, w))] at he
              exact he.deriv.symm),
            hB, Q] using ((deriv V r - t⁻¹ • (V (r + t) - V r)).norm_coe_le_norm w')).trans_lt
      simpa [dist_eq_norm, norm_sub_rev] using ht).tendstoLocallyUniformlyOn.differentiableOn (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), DifferentiableOn ℂ (Q t) (ball z σ) by
      apply Eventually.of_forall
      intro t
      exact (((hhol (r + t)).sub (hhol r)).const_smul t⁻¹).mono
        (ball_subset_closedBall.trans hA)) isOpen_ball).differentiableAt (ball_mem_nhds z (show 0 < σ by dsimp [σ]; linarith))).differentiableWithinAt

abbrev Segment := ↥(Icc (0 : ℝ) 1)

noncomputable def segmentExtend (f : C(Segment, B)) (t : ℝ) : B :=
  f (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℂ B] [CompleteSpace B] in
theorem segmentExtend_continuous (f : C(Segment, B)) : Continuous (segmentExtend f) :=
  f.continuous.comp continuous_projIcc

omit [CompleteSpace B] in
theorem segmentIntegral_norm (f : C(Segment, B)) :
    ‖∫ t in (0 : ℝ)..1, segmentExtend f t‖ ≤ 1 * ‖f‖ := by
  simpa [sub_zero, abs_one, mul_one, one_mul] using (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := segmentExtend f)
      (fun t _ => f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)))

/-- Integration of a compact continuous family is complex linear. -/
noncomputable def segmentIntegral : C(Segment, B) →L[ℂ] B :=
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

theorem reduceFamily_holomorphic {U} (hU : IsOpen U) {F : ℝ × ℂ → B}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hhol : ∀ r, DifferentiableOn ℂ (fun z => F (r, z)) U) r :
    DifferentiableOn ℂ (fun z => reduceFamily F (r, z)) U := by
  have hD := radialPartial_contDiffOn hU hF
  let G : ℂ × ℝ → B := fun p => radialPartial (radialPartial F) (p.2 * r, p.1)
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ univ) :=
    (radialPartial_contDiffOn hU hD).comp ((contDiffOn_snd.mul contDiffOn_const).prodMk contDiffOn_fst)
      (fun p hp => ⟨mem_univ _, hp.1⟩)
  rw [(funext fun z => reduceFamily_integral F (r, z) : (fun z => reduceFamily F (r, z)) =
      (fun z => (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, G (z, t)))]
  exact (((fun {U : Set ℂ} hU {G : ℂ × ℝ → B}
        (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ))
        (hhol : ∀ t : ℝ, DifferentiableOn ℂ (fun z => G (z, t)) U) ↦ show DifferentiableOn ℂ (fun z => ∫ t in (0 : ℝ)..1, G (z, t)) U by
        apply ((segmentIntegral : C(Segment, B) →L[ℂ] B).differentiable.comp_differentiableOn (HolomorphicFamily.differentiableOn_family_of_joint (Icc (0 : ℝ) 1)
            U univ hU isOpen_univ (subset_univ _) G hG (fun t _ => hhol t)) : DifferentiableOn ℂ
            (fun z => segmentIntegral (CompactSmoothFamily.family (Icc (0 : ℝ) 1) G z)) U).congr
        intro z hz
        change (∫ t in (0 : ℝ)..1, G (z, t)) =
          ∫ t in (0 : ℝ)..1, segmentExtend (CompactSmoothFamily.family (Icc (0 : ℝ) 1) G z) t
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
        rw [segmentExtend, projIcc_of_mem zero_le_one ht']
        exact (CompactSmoothFamily.family_apply_of_joint (Icc (0 : ℝ) 1)
          (subset_univ _) G hG.continuousOn hz ⟨t, ht'⟩).symm) hU hG (fun t => (radialPartial_holomorphic hU hD (radialPartial_holomorphic hU hF hhol)) (t * r))).const_smul
      (1 / 2 : ℝ))

/-! ## Actual mixed parameter jets -/

noncomputable def complexPartial (F : ℝ × ℂ → B) (p : ℝ × ℂ) : B :=
  deriv (fun z => F (p.1, z)) p.2

omit [CompleteSpace B] in
theorem complexPartial_eq_real_fderiv {U} (hU : IsOpen U) {F : ℝ × ℂ → B}
    {r} (hhol : DifferentiableOn ℂ (fun z => F (r, z)) U) {z} (hz : z ∈ U) :
    complexPartial F (r, z) = fderiv ℝ (fun z => F (r, z)) z 1 := by
  have heq := congrArg (fun L => L 1) (((hhol.differentiableAt (hU.mem_nhds hz)).hasDerivAt).hasFDerivAt.restrictScalars ℝ).fderiv
  change fderiv ℝ (fun z => F (r, z)) z 1 = (1 : ℂ) • deriv (fun z => F (r, z)) z at heq
  simpa [complexPartial, one_smul] using heq.symm

omit [CompleteSpace B] in
theorem complexPartial_contDiffOn {S} {U} (hS : IsOpen S) (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (S ×ˢ U))
    (hhol : ∀ r ∈ S, DifferentiableOn ℂ (fun z => F (r, z)) U) :
    ContDiffOn ℝ ∞ (complexPartial F) (S ×ˢ U) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ((((hF.contDiffAt ((hS.prod hU).mem_nhds hp)).comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd) : ContDiffAt ℝ ∞ (fun w => F (w.1.1, w.2)) (p, p.2)).fderiv contDiffAt_snd (by simp) : ContDiffAt ℝ ∞
      (fun q => fderiv ℝ (fun z => F (q.1, z)) q.2) p).clm_apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (1 : ℂ)) p)).congr_of_eventuallyEq
  filter_upwards [(hS.prod hU).mem_nhds hp] with q hq
  exact complexPartial_eq_real_fderiv hU (hhol q.1 hq.1) hq.2

/-! ## Interior localization retaining the full radial domain -/

noncomputable def interiorBump {R S : ℝ} (hS : 0 < S) (hSR : S < R) : ContDiffBump (0 : ℝ) where
  rIn := S
  rOut := (S + R) / 2
  rIn_pos := hS
  rIn_lt_rOut := by linarith

noncomputable def interiorCutoff {R S : ℝ} (hS : 0 < S) (hSR : S < R) (r : ℝ) : ℝ :=
  interiorBump hS hSR r * interiorBump hS hSR (-r)

theorem interiorCutoff_contDiff {R S} hS (hSR : S < R) :
    ContDiff ℝ ∞ (interiorCutoff hS hSR) :=
  (interiorBump hS hSR).contDiff.mul ((interiorBump hS hSR).contDiff.comp contDiff_id.neg)

theorem interiorCutoff_even {R S} hS (hSR : S < R) :
    Function.Even (interiorCutoff hS hSR) := by
  intro r
  simp [interiorCutoff, neg_neg, mul_comm]

theorem interiorCutoff_one {R S r} hS (hSR : S < R) (hr : |r| ≤ S) :
    interiorCutoff hS hSR r = 1 := by
  simp [interiorCutoff, (interiorBump hS hSR).one_of_mem_closedBall (show r ∈ closedBall (0 : ℝ) (interiorBump hS hSR).rIn by simpa [mem_closedBall, dist_eq, sub_zero, interiorBump] using hr),
    (interiorBump hS hSR).one_of_mem_closedBall (show -r ∈ closedBall (0 : ℝ) (interiorBump hS hSR).rIn by simpa [mem_closedBall, dist_eq, sub_zero, abs_neg, interiorBump] using hr), mul_one]

theorem interiorCutoff_eventually_zero {R S r} hS (hSR : S < R) (hr : R ≤ |r|) :
    interiorCutoff hS hSR =ᶠ[𝓝 r] (fun _ => 0) := by
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 (show r ∉ tsupport (interiorBump hS hSR : ℝ → ℝ) by
      rw [(interiorBump hS hSR).tsupport_eq]
      simp [mem_closedBall, dist_eq, sub_zero, interiorBump]
      linarith))] with t ht
  change interiorBump hS hSR t = 0 at ht
  simp [interiorCutoff, ht, zero_mul]

noncomputable def interiorLocalized {R S : ℝ} (hS : 0 < S) (hSR : S < R)
    (F : ℝ × ℂ → B) (p : ℝ × ℂ) : B := interiorCutoff hS hSR p.1 • F p

omit [CompleteSpace B] in
theorem interiorLocalized_eq {R S r} hS (hSR : S < R) (hr : |r| ≤ S)
    (F : ℝ × ℂ → B) z : interiorLocalized hS hSR F (r, z) = F (r, z) := by
  simp [interiorLocalized, interiorCutoff_one hS hSR hr, one_smul]

omit [CompleteSpace B] in
theorem interiorLocalized_contDiffOn {R S} hS (hSR : S < R)
    {U} (hU : IsOpen U) {F : ℝ × ℂ → B}
    (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U)) :
    ContDiffOn ℝ ∞ (interiorLocalized hS hSR F) (univ ×ˢ U) := by
  intro p hp
  by_cases hr : |p.1| < R
  · exact (((interiorCutoff_contDiff hS hSR).comp contDiff_fst).contDiffAt.smul
      (hF.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨abs_lt.1 hr, hp.2⟩))).contDiffWithinAt
  · have hz := (interiorCutoff_eventually_zero hS hSR (le_of_not_gt hr)).comp_tendsto
      (continuous_fst.tendsto p)
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : B)) p).congr_of_eventuallyEq
    filter_upwards [hz] with q hq
    change interiorCutoff hS hSR q.1 = 0 at hq
    simp [interiorLocalized, hq, zero_smul]

omit [CompleteSpace B] in
theorem interiorLocalized_even {R S} hS (hSR : S < R) {F : ℝ × ℂ → B} {z}
    (he : ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) :
    Function.Even (fun r => interiorLocalized hS hSR F (r, z)) := by
  intro r
  by_cases hr : |r| < R
  · simp [interiorLocalized, interiorCutoff_even hS hSR r, he r (abs_lt.1 hr)]
  · have hz := (interiorCutoff_eventually_zero hS hSR (le_of_not_gt hr)).eq_of_nhds
    simp [interiorLocalized, interiorCutoff_even hS hSR r, hz, zero_smul]

omit [CompleteSpace B] in
theorem radialJet_interiorLocalized_eq {R S} hS (hSR : S < R)
    (F : ℝ × ℂ → B) z k {r} (hr : r ∈ Ioo (-S) S) :
    radialJet (interiorLocalized hS hSR F) k r z = radialJet F k r z := by grind [radialJet_congr, interiorLocalized_eq, abs_lt]

/-- No radial radius is lost: localization is chosen around each interior
point while the canonical jet itself remains unchanged. -/
theorem radialJet_joint_contDiffOn_full {R} (hR : 0 < R) {U} (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U)) k :
    ContDiffOn ℝ ∞ (fun p => radialJet F k p.1 p.2) (Ioo (-R) R ×ˢ U) := by
  intro p hp
  let S := (|p.1| + R) / 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith [abs_lt.2 hp.1]
  exact ((((radialJet_joint_contDiffOn hU (interiorLocalized_contDiffOn hS hSR hU hF) k).mono (Set.prod_mono (subset_univ _) (Subset.refl _))).congr
      (fun q hq => (radialJet_interiorLocalized_eq hS hSR F q.2 k hq.1).symm) : ContDiffOn ℝ ∞ (fun q => radialJet F k q.1 q.2) (Ioo (-S) S ×ˢ U)).contDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨(abs_lt.1 (by dsimp [S]; linarith [abs_lt.2 hp.1]) : p.1 ∈ Ioo (-S) S), hp.2⟩)).contDiffWithinAt

theorem radialJet_holomorphic_full {R} (hR : 0 < R) {U} (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U))
    (hhol : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z => F (r, z)) U) k
    {r} (hr : r ∈ Ioo (-R) R) : DifferentiableOn ℂ (radialJet F k r ·) U := by
  let S := (|r| + R) / 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith [abs_lt.2 hr]
  exact ((fun {U : Set ℂ} hU {F : ℝ × ℂ → B}
        (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
        (hhol : ∀ r : ℝ, DifferentiableOn ℂ (fun z => F (r, z)) U) k r ↦ show DifferentiableOn ℂ (radialJet F k r ·) U by
        induction k generalizing r with
        | zero => exact hhol r
        | succ k ih =>
          simp only [radialJet_succ]
          exact (reduceFamily_holomorphic hU (radialJet_joint_contDiffOn hU hF k) ih r)) hU (interiorLocalized_contDiffOn hS hSR hU hF)
      ((fun {R S : ℝ} hS (hSR : S < R)
        {U : Set ℂ} {F : ℝ × ℂ → B}
        (hhol : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z => F (r, z)) U) r ↦ show DifferentiableOn ℂ (fun z => interiorLocalized hS hSR F (r, z)) U by
          by_cases hr : |r| < R
          · exact (hhol r (abs_lt.1 hr)).const_smul (interiorCutoff hS hSR r)
          · have hz := (interiorCutoff_eventually_zero hS hSR (le_of_not_gt hr)).eq_of_nhds
            simp only [interiorLocalized, hz, zero_smul]
            exact differentiableOn_const _) hS hSR hhol) k r).congr (fun z _ => (radialJet_interiorLocalized_eq hS hSR F z k (abs_lt.1 (by dsimp [S]; linarith [abs_lt.2 hr]) : r ∈ Ioo (-S) S)).symm)

omit [CompleteSpace B] in
theorem radialJet_even_full {R} (hR : 0 < R) {F : ℝ × ℂ → B} {z}
    (he : ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) k
    {r} (hr : r ∈ Ioo (-R) R) : radialJet F k (-r) z = radialJet F k r z := by
  let S := (|r| + R) / 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith [abs_lt.2 hr]
  have hrS : r ∈ Ioo (-S) S := abs_lt.1 (by dsimp [S]; linarith [abs_lt.2 hr])
  rw [← radialJet_interiorLocalized_eq hS hSR F z k (show -r ∈ Ioo (-S) S by constructor <;> linarith [hrS.1, hrS.2]),
    ← radialJet_interiorLocalized_eq hS hSR F z k hrS]
  exact radialJet_even (interiorLocalized_even hS hSR he) k r

theorem axisJet_derivatives_full {R} (hR : 0 < R) {U} (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U))
    (he : ∀ z ∈ U, ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) k
    {X} (hX : X ∈ Ico (0 : ℝ) (R ^ 2)) {z} (hz : z ∈ U) :
    (axisJet F k (X, z) = iteratedDerivWithin k (fun Y => F (sqrt Y, z)) (Ici 0) X) ∧
      (0 < X → axisJet F k (X, z) = iteratedDeriv k (fun Y => F (sqrt Y, z)) X) := by
  have hD : sqrt X < R := by nlinarith [sq_sqrt hX.1, sqrt_nonneg X, hX.2]
  let S := (sqrt X + R) / 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith
  have hB : sqrt X ∈ Ioo (-S) S := by grind [sqrt_nonneg]
  let G := interiorLocalized hS hSR F
  have hG : ContDiff ℝ ∞ (fun r => G (r, z)) := contDiffOn_univ.1
    ((interiorLocalized_contDiffOn hS hSR hU hF : ContDiffOn ℝ ∞ G (univ ×ˢ U)).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r _ => ⟨mem_univ r, hz⟩))
  have heG : Function.Even (fun r => G (r, z)) := interiorLocalized_even hS hSR (he z hz)
  have hEq : (fun Y => G (sqrt Y, z)) =ᶠ[𝓝 X] (fun Y => F (sqrt Y, z)) := (show (fun r => G (r, z)) =ᶠ[𝓝 (sqrt X)] (fun r => F (r, z)) by
        filter_upwards [isOpen_Ioo.mem_nhds hB] with r hr
        exact interiorLocalized_eq hS hSR (abs_lt.2 hr).le F z).comp_tendsto (continuous_sqrt.tendsto X)
  have hA : axisJet F k (X, z) = axisJet G k (X, z) :=
    (radialJet_interiorLocalized_eq hS hSR F z k hB).symm
  constructor
  · rw [hA, axisJet_eq_iteratedDerivWithin hG heG k hX.1]
    simp [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [(hEq.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hEq.eq_of_nhds k]
  · intro hC
    rw [hA, axisJet_eq_iteratedDeriv_pos hG heG k hC]
    exact hEq.iteratedDeriv_eq k

theorem axisJet_eq_ordinary_full {R} (hR : 0 < R) {U} (hU : IsOpen U)
    {F : ℝ × ℂ → B} (hF : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U))
    (he : ∀ z ∈ U, ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) k
    {X} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2)) {z} (hz : z ∈ U) :
    axisJet F k (X, z) = iteratedDeriv k (fun Y => F (sqrt Y, z)) X := by grind [axisJet_derivatives_full]

end Holomorphic

end NavierStokes.BoundaryAxisJets
