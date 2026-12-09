module

public import NavierStokes.EvenSmoothDescent
public import NavierStokes.ParametricRephase
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Conv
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
public import Std.Data.DTreeMap.Internal.Balancing
public import Mathlib.Analysis.Calculus.Deriv.Prod
open Real

@[expose] public section

/-!
# Joint smoothness of even descent

This module treats a real auxiliary parameter and a real radial coordinate.
The full derivative on the closed half-plane is proved before any higher-order
regularity is inferred. Separate smoothness is not used as a substitute for
joint smoothness.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.ParametricEvenDescent
open scoped Topology ContDiff

universe u

abbrev Plane := ℝ × ℝ

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def EvenRadial (F : Plane → E) : Prop :=
  ∀ p, Function.Even (fun r => F (p, r))

noncomputable def parameterPartial (F : Plane → E) (q : Plane) : E :=
  deriv (fun p => F (p, q.2)) q.1

noncomputable def radialPartial (F : Plane → E) (q : Plane) : E :=
  deriv (fun r => F (q.1, r)) q.2

noncomputable def radialReduce (F : Plane → E) (q : Plane) : E :=
  EvenSmoothDescent.radialDerivative (fun r => F (q.1, r)) q.2

noncomputable def descend (F : Plane → E) (q : Plane) : E :=
  F (q.1, sqrt q.2)

noncomputable def planeDerivative (F : Plane → E) (q : Plane) : Plane →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (parameterPartial F q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (radialReduce F q)

omit [CompleteSpace E] in
theorem parameterPartial_eq_fderiv {F : Plane → E} (hF : ContDiff ℝ ∞ F) q :
    parameterPartial F q = fderiv ℝ F q (1, 0) := (((contDiff_infty_iff_fderiv.1 hF).1 q).hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv

omit [CompleteSpace E] in
theorem radialPartial_eq_fderiv {F : Plane → E} (hF : ContDiff ℝ ∞ F) q :
    radialPartial F q = fderiv ℝ F q (0, 1) := (((contDiff_infty_iff_fderiv.1 hF).1 q).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv

omit [CompleteSpace E] in
theorem contDiff_parameterPartial {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterPartial F) := by
  rw [(funext (parameterPartial_eq_fderiv hF) : parameterPartial F = fun q => fderiv ℝ F q (1, 0))]
  exact (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const

omit [CompleteSpace E] in
theorem contDiff_radialPartial {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (radialPartial F) := by
  rw [(funext (radialPartial_eq_fderiv hF) : radialPartial F = fun q => fderiv ℝ F q (0, 1))]
  exact (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const

theorem contDiff_radialReduce {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (radialReduce F) := by
  let K : Plane × ℝ → E := fun z => radialPartial (radialPartial F) (z.1.1, z.2 * z.1.2)
  rw [(funext ((fun F q ↦ show radialReduce F q = (1 / 2 : ℝ) •
      ∫ t in (0 : ℝ)..1, radialPartial (radialPartial F) (q.1, t * q.2) by
      simp only [radialReduce, EvenSmoothDescent.radialDerivative, EvenSmoothDescent.average,
        radialPartial, iteratedDeriv_succ]
      simp only [iteratedDeriv_zero]) F) : radialReduce F = fun q => (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, K (q, t))]
  exact (contDiffOn_univ.1 (ParametricRephase.intervalIntegral_contDiffOn_of_joint K univ isOpen_univ
      ((contDiff_radialPartial (contDiff_radialPartial hF)).comp
          (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)) : ContDiff ℝ ∞ K).contDiffOn 0 1 zero_le_one) : ContDiff ℝ ∞ (fun q => ∫ t in (0 : ℝ)..1, K (q, t))).const_smul (1 / 2 : ℝ)

omit [CompleteSpace E] in
theorem even_parameterPartial {F : Plane → E} (hEven : EvenRadial F) :
    EvenRadial (parameterPartial F) := by
  intro p r
  exact congrArg (fun f => deriv f p) (funext fun p => hEven p r : (fun p => F (p, -r)) = fun p => F (p, r))

omit [CompleteSpace E] in
theorem even_radialReduce {F : Plane → E} (hEven : EvenRadial F) :
    EvenRadial (radialReduce F) := by
  intro p r
  exact EvenSmoothDescent.even_radialDerivative (hEven p) r

theorem contDiff_planeDerivative {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (planeDerivative F) :=
  (contDiff_const.smulRight (contDiff_parameterPartial hF)).add
    (contDiff_const.smulRight (contDiff_radialReduce hF))

omit [CompleteSpace E] in
theorem even_planeDerivative {F : Plane → E} (hEven : EvenRadial F) :
    EvenRadial (planeDerivative F) := by
  intro p r
  simp [planeDerivative, even_parameterPartial hEven p r, even_radialReduce hEven p r]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_descend {F : Plane → E} (hF : Continuous F) : Continuous (descend F) :=
  hF.comp (continuous_fst.prodMk (continuous_sqrt.comp continuous_snd))

theorem hasFDerivAt_descend_pos {F : Plane → E} (hF : ContDiff ℝ ∞ F)
    (hEven : EvenRadial F) {q} (hq : 0 < q.2) :
    HasFDerivAt (descend F) (descend (planeDerivative F) q) q := by
  rw [(show descend (planeDerivative F) q =
      (fderiv ℝ F (q.1, sqrt q.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((1 / (2 * sqrt q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) by
      apply ContinuousLinearMap.ext
      intro v
      change v.1 • parameterPartial F (q.1, sqrt q.2) +
          v.2 • radialReduce F (q.1, sqrt q.2) =
        fderiv ℝ F (q.1, sqrt q.2) (v.1, (1 / (2 * sqrt q.2)) * v.2)
      rw [(fun {F : Plane → E} hF (q v : Plane) ↦ show fderiv ℝ F q v = v.1 • parameterPartial F q + v.2 • radialPartial F q by
          rw [parameterPartial_eq_fderiv hF, radialPartial_eq_fderiv hF]
          conv_lhs => rw [(show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp)]
          rw [map_add, map_smul, map_smul]) hF, (fun {F : Plane → E} hF
        (hEven : EvenRadial F) q ↦ show radialPartial F q = (2 * q.2) • radialReduce F q by
          exact (EvenSmoothDescent.radialDerivative_identity (hF.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (fun r => F (q.1, r))) (hEven q.1) q.2).symm) hF hEven, smul_smul]
      congr 1
      congr 1
      have hn : sqrt q.2 ≠ 0 := (sqrt_pos.2 hq).ne'
      field_simp)]
  exact (((contDiff_infty_iff_fderiv.1 hF).1 (q.1, sqrt q.2)).hasFDerivAt.comp q ((hasFDerivAt_fst : HasFDerivAt (fun z => z.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) q).prodMk ((hasDerivAt_sqrt hq.ne').comp_hasFDerivAt q
          (hasFDerivAt_snd : HasFDerivAt (fun z => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q))))

theorem contDiffOn_descend_nat (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (F : Plane → V), ContDiff ℝ ∞ F → EvenRadial F →
        ContDiffOn ℝ n (descend F) (univ ×ˢ Ici (0 : ℝ)) := by
  induction n with
  | zero =>
    intro V _ _ _ F hF hA
    exact contDiffOn_zero.2 (continuous_descend hF.continuous).continuousOn
  | succ n ih =>
    intro V _ _ _ F hF hA
    have hd : ∀ (q : Plane), HasFDerivWithinAt (descend F) (descend (planeDerivative F) q)
      (univ ×ˢ Ici (0 : ℝ)) q := by
      intro q
      let s : Set Plane := univ ×ˢ Ioi (0 : ℝ)
      simpa [s, closure_prod_eq, closure_univ, closure_Ioi] using (hasFDerivWithinAt_closure_of_tendsto_fderiv (fun z hz => (hasFDerivAt_descend_pos hF hA hz.2).differentiableAt.differentiableWithinAt : DifferentiableOn ℝ (descend F) s)
          (convex_univ.prod (convex_Ioi 0)) (isOpen_univ.prod isOpen_Ioi)
          (fun _ _ => (continuous_descend hF.continuous).continuousAt.continuousWithinAt)
          ((((continuous_descend (contDiff_planeDerivative hF).continuous).tendsto q).mono_left
              nhdsWithin_le_nhds : Tendsto (descend (planeDerivative F)) (𝓝[s] q)
          (𝓝 (descend (planeDerivative F) q))).congr' (show fderiv ℝ (descend F) =ᶠ[𝓝[s] q] descend (planeDerivative F) by
              filter_upwards [self_mem_nhdsWithin] with z hz
              exact (hasFDerivAt_descend_pos hF hA hz.2).fderiv).symm))
    simpa [Nat.cast_add, Nat.cast_one] using
      (contDiffOn_succ_of_fderivWithin
        (fun q _ => (hd q).differentiableWithinAt) (by simp) ((ih (Plane →L[ℝ] V) (planeDerivative F)
            (contDiff_planeDerivative hF) (even_planeDerivative hA)).congr fun q hq => (hd q).fderivWithin ((uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0) : UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ) : Set Plane)) q hq) : ContDiffOn ℝ n
        (fderivWithin ℝ (descend F) (univ ×ˢ Ici (0 : ℝ)))
        (univ ×ˢ Ici (0 : ℝ))))

/-- Joint smoothness in the auxiliary parameter and the squared radial variable. -/
theorem contDiffOn_descend {F : Plane → E} (hF : ContDiff ℝ ∞ F)
    (hEven : EvenRadial F) :
    ContDiffOn ℝ ∞ (descend F) (univ ×ˢ Ici (0 : ℝ)) := by grind [contDiffOn_infty, contDiffOn_descend_nat]

noncomputable def localized (a A R : ℝ) (F : Plane → E) (q : Plane) : E :=
  (EvenSmoothDescent.evenCutoff A (q.1 - a) *
    EvenSmoothDescent.evenCutoff R q.2) • F q

theorem cutoff_eventually_zero {R x} (hR : 0 < R) (hx : R ≤ |x|) :
    EvenSmoothDescent.evenCutoff R =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [EvenSmoothDescent.localized_eventually_zero hR hx (fun _ => (1 : ℝ))]
    with y hy
  change EvenSmoothDescent.evenCutoff R y * 1 = 0 at hy
  simpa [mul_one] using hy

omit [CompleteSpace E] in
theorem localized_eventually_zero_parameter {a A R} (hA : 0 < A)
    {q} (hq : A ≤ |q.1 - a|) (F : Plane → E) :
    localized a A R F =ᶠ[𝓝 q] (fun _ => 0) := by
  filter_upwards [((cutoff_eventually_zero hA hq).comp_tendsto
      ((continuous_fst.fun_sub continuous_const).tendsto q))] with z hz
  change EvenSmoothDescent.evenCutoff A (z.1 - a) = 0 at hz
  simp [localized, hz, zero_mul, zero_smul]

omit [CompleteSpace E] in
theorem localized_eventually_zero_radial {a A R} (hR : 0 < R)
    {q} (hq : R ≤ |q.2|) (F : Plane → E) :
    localized a A R F =ᶠ[𝓝 q] (fun _ => 0) := by
  filter_upwards [((cutoff_eventually_zero hR hq).comp_tendsto (continuous_snd.tendsto q))] with z hz
  change EvenSmoothDescent.evenCutoff R z.2 = 0 at hz
  simp [localized, hz, mul_zero, zero_smul]

omit [CompleteSpace E] in
theorem contDiff_localized {a A R} (hA : 0 < A) (hR : 0 < R) {F : Plane → E}
    (hF : ContDiffOn ℝ ∞ F (Ioo (a - A) (a + A) ×ˢ Ioo (-R) R)) :
    ContDiff ℝ ∞ (localized a A R F) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hp : |q.1 - a| < A
  · by_cases hr : |q.2| < R
    · have hB : q ∈ Ioo (a - A) (a + A) ×ˢ Ioo (-R) R := by
              constructor
              · rcases abs_lt.1 hp with ⟨h1, h2⟩
                constructor <;> linarith
              · exact abs_lt.1 hr
      exact (((EvenSmoothDescent.contDiff_evenCutoff A).comp
          (contDiff_fst.sub contDiff_const)).mul
        ((EvenSmoothDescent.contDiff_evenCutoff R).comp contDiff_snd)).contDiffAt.smul
          (hF.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hB))
    · exact contDiffAt_const.congr_of_eventuallyEq
              (localized_eventually_zero_radial hR (le_of_not_gt hr) F)
  · exact contDiffAt_const.congr_of_eventuallyEq
            (localized_eventually_zero_parameter hA (le_of_not_gt hp) F)

omit [CompleteSpace E] in
theorem even_localized {a A R} (hA : 0 < A) (hR : 0 < R) {F : Plane → E}
    (he : ∀ p ∈ Ioo (a - A) (a + A), ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r)) :
    EvenRadial (localized a A R F) := by
  intro p r
  change localized a A R F (p, -r) = localized a A R F (p, r)
  by_cases hp : |p - a| < A
  · by_cases hr : |r| < R
    · have hB : p ∈ Ioo (a - A) (a + A) := by
              rcases abs_lt.1 hp with ⟨h1, h2⟩
              constructor <;> linarith
      change (EvenSmoothDescent.evenCutoff A (p - a) *
          EvenSmoothDescent.evenCutoff R (-r)) • F (p, -r) = _
      rw [EvenSmoothDescent.even_evenCutoff R r, he p hB r (abs_lt.1 hr)]
      rfl
    · have hr' : R ≤ |r| := le_of_not_gt hr
      rw [(localized_eventually_zero_radial hR (q := (p, -r)) (show R ≤ |-r| by simpa [abs_neg] using hr') F).eq_of_nhds,
        (localized_eventually_zero_radial hR (q := (p, r)) hr' F).eq_of_nhds]
  · have hp' : A ≤ |p - a| := le_of_not_gt hp
    rw [(localized_eventually_zero_parameter hA (q := (p, -r)) hp' F).eq_of_nhds,
      (localized_eventually_zero_parameter hA (q := (p, r)) hp' F).eq_of_nhds]

/-- Local joint smoothness on an open parameter set and a closed radial half-interval. -/
theorem contDiffOn_descend_local {U} (hU : IsOpen U) {R} (hR : 0 < R)
    {F : Plane → E} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ioo (-R) R))
    (he : ∀ p ∈ U, ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r)) :
    ContDiffOn ℝ ∞ (descend F) (U ×ˢ Ico 0 (R ^ 2)) := by
  intro q hq
  rcases q with ⟨p, X⟩
  by_cases hz : X = 0
  · subst X
    rcases Metric.mem_nhds_iff.1 (hU.mem_nhds hq.1) with ⟨A, hA, hB⟩
    have hs : Ioo (p - A) (p + A) ⊆ U := by
      simpa [ball_eq_Ioo] using hB
    exact ((fun {a A R : ℝ} (hA : 0 < A) (hR : 0 < R)
      {F : Plane → E}
      (hF : ContDiffOn ℝ ∞ F (Ioo (a - A) (a + A) ×ˢ Ioo (-R) R))
      (he : ∀ p ∈ Ioo (a - A) (a + A), ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r)) ↦ show ContDiffWithinAt ℝ ∞ (descend F) (univ ×ˢ Ici (0 : ℝ)) (a, 0) by
        have hEq := (show descend (localized a A R F) =ᶠ[𝓝 (a, 0)] descend F by
            exact ((show localized a A R F =ᶠ[𝓝 (a, 0)] F by
                have hp : (fun q : Plane => EvenSmoothDescent.evenCutoff A (q.1 - a))
                    =ᶠ[𝓝 (a, 0)] (fun _ => 1) :=
                  (EvenSmoothDescent.evenCutoff_eventually_one A).comp_tendsto
                    (by simpa [sub_self] using
                      ((continuous_fst.fun_sub (continuous_const : Continuous (fun _ => a))).tendsto
                        (a, (0 : ℝ))))
                have hr : (fun q => EvenSmoothDescent.evenCutoff R q.2)
                    =ᶠ[𝓝 (a, 0)] (fun _ => 1) :=
                  (EvenSmoothDescent.evenCutoff_eventually_one R).comp_tendsto
                    (continuous_snd.tendsto (a, (0 : ℝ)))
                filter_upwards [hp, hr] with q hq1 hq2
                simp [localized, hq1, hq2, one_mul, one_smul])).comp_tendsto (by
              simpa [comp_apply, sqrt_zero] using
                (continuous_fst.prodMk (continuous_sqrt.comp continuous_snd)).tendsto
                  (a, (0 : ℝ))))
        exact ((contDiffOn_descend (contDiff_localized hA hR hF) (even_localized hA hR he)) (a, 0) (by simp)).congr_of_eventuallyEq
          (hEq.symm.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds.symm) hA hR (hF.mono (Set.prod_mono hs (Subset.refl _)) : ContDiffOn ℝ ∞ F (Ioo (p - A) (p + A) ×ˢ Ioo (-R) R)) (fun a ha r hr => he a (hs ha) r hr : ∀ a ∈ Ioo (p - A) (p + A), ∀ r ∈ Ioo (-R) R,
        F (a, -r) = F (a, r))).mono
      (Set.prod_mono (subset_univ _) Ico_subset_Ici_self)
  · have hC : 0 < X := lt_of_le_of_ne hq.2.1 (Ne.symm hz)
    exact ((hF.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds (⟨hq.1, (show sqrt X ∈ Ioo (-R) R by
        constructor
        · linarith [sqrt_nonneg X]
        · nlinarith [sq_sqrt hq.2.1, sqrt_nonneg X, hq.2.2])⟩ : (p, sqrt X) ∈ U ×ˢ Ioo (-R) R)) : ContDiffAt ℝ ∞ F (p, sqrt X)).comp (p, X)
        (contDiffAt_fst.prodMk ((contDiffAt_sqrt hz).comp (p, X) contDiffAt_snd))).contDiffWithinAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- Exact recovery of the original radial field after substituting a square. -/
theorem descend_square_local {U : Set ℝ} {R} {F : Plane → E}
    (he : ∀ p ∈ U, ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r))
    {p r} (hp : p ∈ U) (hr : r ∈ Ioo (-R) R) :
    descend F (p, r ^ 2) = F (p, r) :=
  EvenSmoothDescent.descent_square_local (f := fun r => F (p, r)) (he p hp) hr

end NavierStokes.ParametricEvenDescent
