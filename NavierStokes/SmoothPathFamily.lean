module

public import NavierStokes.ParametricODE
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.CompactOpen
open ContinuousMap

@[expose] public section

/-!
# Jointly smooth functions as smooth families of continuous paths

The first derivative is proved with a uniform mean-value remainder estimate.
Continuity into the supremum-norm path space follows from compact-open currying.
All path derivatives are constructed from genuine parameter derivatives.
-/

namespace NavierStokes.SmoothPathFamily

noncomputable section

open Set Filter Function Metric Asymptotics
open scoped Topology ContDiff

universe u

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ}

/-- Canonical continuous path where the slice is continuous, zero elsewhere.
Only values in the stated open parameter domain enter any theorem. -/
noncomputable def pathFamily (F : P × ℝ → E) (p : P) : C(Icc a b, E) := by
  classical
  exact if h : Continuous (fun t : Icc a b => F (p, t)) then ⟨_, h⟩ else 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem pathFamily_apply (F : P × ℝ → E) p
    (hp : Continuous (fun t : Icc a b => F (p, t))) t :
    pathFamily (a := a) (b := b) F p t = F (p, t) := by
  simp [pathFamily, dite_eq_left hp, coe_mk]

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem slice_continuous {U} {F : P × ℝ → E}
    (hF : ContinuousOn F (U ×ˢ Icc a b)) {p} (hp : p ∈ U) :
    Continuous (fun t : Icc a b => F (p, t)) :=
  hF.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    (⟨hp, ·.2⟩)

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
/-- Compact-open continuity becomes norm continuity because the time interval
is compact. No smoothness of a path map is assumed here. -/
theorem continuousOn_pathFamily {U} {F : P × ℝ → E}
    (hF : ContinuousOn F (U ×ˢ Icc a b)) :
    ContinuousOn (pathFamily (a := a) (b := b) F) U := by
  apply continuousOn_iff_continuous_domRestrict.2
  apply continuous_of_continuous_uncurry
  convert! (hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.2, z.2.2⟩) : Continuous (fun z : U × Icc a b => F (z.1, z.2))) using 1
  funext z
  exact pathFamily_apply F z.1 (slice_continuous hF z.1.2) z.2

noncomputable def flipLinear : C(Icc a b, P →L[ℝ] E) →ₗ[ℝ] P →ₗ[ℝ] C(Icc a b, E) where
  toFun g := {
    toFun := fun v => ⟨fun t => g t v, g.continuous.clm_apply continuous_const⟩
    map_add' := by intros; ext t; exact map_add (g t) _ _
    map_smul' := by intros; ext t; exact map_smul (g t) _ _ }
  map_add' := by intros; ext v t; rfl
  map_smul' := by intros; ext v t; rfl

theorem norm_flipLinear_le (g : C(Icc a b, P →L[ℝ] E)) v :
    ‖flipLinear g v‖ ≤ ‖g‖ * ‖v‖ := by
  apply (norm_le (flipLinear g v)
    (mul_nonneg (norm_nonneg g) (norm_nonneg v))).2
  intro t
  exact ((g t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg v))

/-- Reorder the continuous time variable and the bounded linear parameter
variable. This is a proved bounded linear operation. -/
noncomputable def flipPath : C(Icc a b, P →L[ℝ] E) →L[ℝ] P →L[ℝ] C(Icc a b, E) :=
  (flipLinear (P := P) (E := E) (a := a) (b := b)).mkContinuous₂
    (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) 1
    (fun (g : C(Icc a b, P →L[ℝ] E)) v => by
      simpa [one_mul] using norm_flipLinear_le g v)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The key uniform differentiability theorem. Joint continuity of the actual
slice derivative supplies a common remainder estimate for every time point. -/
theorem hasFDerivAt_pathFamily {U} (hU : IsOpen U)
    F (G : P × ℝ → P →L[ℝ] E)
    (hF : ContinuousOn F (U ×ˢ Icc a b))
    (hG : ContinuousOn G (U ×ˢ Icc a b))
    (hderiv : ∀ p ∈ U, ∀ t : Icc a b, HasFDerivAt (fun q => F (q, t)) (G (p, t)) p)
    {p} (hp : p ∈ U) :
    HasFDerivAt (pathFamily (a := a) (b := b) F)
      (flipPath (P := P) (E := E) (pathFamily (a := a) (b := b) G p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply isLittleO_iff.2
  intro ε hε
  have hA : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  obtain ⟨δ, hδ, hδmem⟩ := Metric.eventually_nhds_iff.1
    (hA.and (show ∀ᶠ q in 𝓝 p,
      ‖pathFamily (a := a) (b := b) G q - pathFamily G p‖ < ε by simpa [dist_eq_norm] using (Metric.tendsto_nhds.1 ((continuousOn_pathFamily hG).continuousAt (hU.mem_nhds hp) : ContinuousAt (pathFamily (a := a) (b := b) G) p) ε hε)))
  filter_upwards [ball_mem_nhds (0 : P) hδ] with v hv
  have hv' : p + v ∈ ball p δ := by aesop
  have hq := (hδmem hv').1
  apply (norm_le _ (mul_nonneg hε.le (norm_nonneg v))).2
  intro t
  have flipPath_apply (g : C(Icc a b, P →L[ℝ] E)) (v : P) (t : Icc a b) :
      flipPath (P := P) (E := E) g v t = g t v := rfl
  simp [ContinuousMap.sub_apply, flipPath_apply,
    pathFamily_apply F (p + v) (slice_continuous hF hq),
    pathFamily_apply F p (slice_continuous hF hp),
    pathFamily_apply G p (slice_continuous hG hp)]
  have hd : ∀ q ∈ ball p δ,
      HasFDerivWithinAt (fun q => F (q, t) - G (p, t) q)
        (G (q, t) - G (p, t)) (ball p δ) q := by
    intro q hq'
    exact ((hderiv q (hδmem hq').1 t).sub (G (p, t)).hasFDerivAt).hasFDerivWithinAt
  have heq : F (p + v, t) - F (p, t) - G (p, t) v =
      (F (p + v, t) - G (p, t) (p + v)) - (F (p, t) - G (p, t) p) := by
    rw [map_add]
    abel
  rw [heq]
  simpa [add_sub_cancel_left] using ((convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hd (by
          intro q hq'
          calc
            _ = ‖(pathFamily G q - pathFamily G p : C(Icc a b, P →L[ℝ] E)) t‖ := by
              simp [ContinuousMap.sub_apply, pathFamily_apply G q (slice_continuous hG (hδmem hq').1),
                pathFamily_apply G p (slice_continuous hG hp)]
            _ ≤ ‖pathFamily (a := a) (b := b) G q - pathFamily G p‖ :=
              norm_coe_le_norm _ t
            _ ≤ ε := (hδmem hq').2.le) (mem_ball_self hδ) hv')

/-- The actual parameter derivative, obtained by restricting the joint derivative
to the parameter direction. -/
noncomputable def parameterDerivative (F : P × ℝ → E) (z : P × ℝ) : P →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Joint C∞ regularity on an open product containing the compact time interval
implies C∞ dependence as a path in the supremum norm. -/
theorem contDiffOn_pathFamily_of_joint U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (F : P × ℝ → E) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (pathFamily (a := a) (b := b) F) U := by
  apply contDiffOn_infty.2
  intro n
  exact (fun U V
      (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V) (n : ℕ) ↦ show ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : P × ℝ → W),
        ContDiffOn ℝ n F (U ×ˢ V) →
        ContDiffOn ℝ n (pathFamily (a := a) (b := b) F) U by
      induction n with
      | zero =>
        intro W _ _ F hF
        exact contDiffOn_zero.2 (continuousOn_pathFamily
          (hF.continuousOn.mono (Set.prod_mono Subset.rfl hI)))
      | succ n ih =>
        intro W _ _ F hF
        have hA := (contDiffOn_succ_iff_fderiv_of_isOpen (hU.prod hV)).1 (show ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F (U ×ˢ V) by simpa [Nat.cast_add, Nat.cast_one] using hF)
        have hD : ContDiffOn ℝ n (parameterDerivative F) (U ×ˢ V) :=
          hA.2.2.clm_comp contDiffOn_const
        let L : C(Icc a b, P →L[ℝ] W) →L[ℝ] P →L[ℝ] C(Icc a b, W) :=
          flipPath (P := P) (E := W) (a := a) (b := b)
        simpa [Nat.cast_add, Nat.cast_one] using (show ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
            (pathFamily (a := a) (b := b) F) U by
            apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).2
            refine ⟨?_, _, (show ContDiffOn ℝ n
              (fun p => flipPath (P := P) (E := W) (a := a) (b := b)
                (pathFamily (a := a) (b := b) (parameterDerivative F) p)) U by exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
                    (E := C(Icc a b, P →L[ℝ] W)) (F := P →L[ℝ] C(Icc a b, W)) L : ContDiff ℝ (n : WithTop ℕ∞) L).comp_contDiffOn (ih (parameterDerivative F) hD)), fun p hp => ((show ∀ p ∈ U, HasFDerivAt (pathFamily (a := a) (b := b) F)
              (flipPath (P := P) (E := W) (pathFamily (a := a) (b := b) (parameterDerivative F) p)) p by
                intro p hp
                apply hasFDerivAt_pathFamily hU F (parameterDerivative F) (hF.continuousOn.mono (Set.prod_mono Subset.rfl hI) : ContinuousOn F (U ×ˢ Icc a b)) (hD.continuousOn.mono (Set.prod_mono Subset.rfl hI) : ContinuousOn (parameterDerivative F) (U ×ˢ Icc a b)) _ hp
                intro q hq t
                exact ((hA.1 (q, (t : ℝ)) ⟨hq, hI t.2⟩).differentiableAt
                    ((hU.prod hV).mem_nhds ⟨hq, hI t.2⟩)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q (t : ℝ))) p hp).hasFDerivWithinAt⟩
            intro hω
            exact (WithTop.coe_ne_top hω).elim)) U V hU hV hI n F
    (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))

/-- Every actual path jet evaluates to the genuine iterated parameter derivative
of the original scalar-time slice. -/
theorem iteratedFDeriv_pathFamily_apply U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (F : P × ℝ → E) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    {p} (hp : p ∈ U) k v t :
    (iteratedFDeriv ℝ k (pathFamily (a := a) (b := b) F) p v) t =
      iteratedFDeriv ℝ k (fun q => F (q, t)) p v := by
  let ev : C(Icc a b, E) →L[ℝ] E := evalCLM ℝ t
  have hv := congrArg (fun L => L v) ((ev.iteratedFDerivWithin_comp_left ((contDiffOn_pathFamily_of_joint U V hU hV hI F hF) p hp) hU.uniqueDiffOn hp
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).symm.trans (iteratedFDerivWithin_congr (𝕜 := ℝ) (show EqOn (ev ∘ pathFamily (a := a) (b := b) F) (fun q => F (q, t)) U by
          intro q hq
          exact pathFamily_apply F q
            (slice_continuous (hF.continuousOn.mono (Set.prod_mono Subset.rfl hI)) hq) t) hp k))
  change (iteratedFDerivWithin ℝ k (pathFamily F) U p v) t =
    iteratedFDerivWithin ℝ k (fun q => F (q, t)) U p v at hv
  simpa [iteratedFDerivWithin_of_isOpen k hU hp] using hv

section ODE

variable [CompleteSpace E] (hab : a ≤ b)

/-- The actual finite-interval ODE solution for the supplied joint coefficient
and forcing families. -/
noncomputable def odeFamily (A : P × ℝ → E →L[ℝ] E) (x₀ : P → E)
    (f : P × ℝ → E) (p : P) : C(Icc a b, E) :=
  ParametricODE.solution hab (pathFamily A p) (x₀ p) (pathFamily f p)

/-- Directly closes the joint-smoothness interface of `ParametricODE`. -/
theorem contDiffOn_odeFamily_of_joint U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    A x₀ (f : P × ℝ → E)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (odeFamily hab A x₀ f) U :=
  ParametricODE.contDiffOn_solution_family hab (pathFamily A) x₀ (pathFamily f)
    (contDiffOn_pathFamily_of_joint U V hU hV hI A hA) hx₀
    (contDiffOn_pathFamily_of_joint U V hU hV hI f hf)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem odeFamily_initial A x₀
    (f : P × ℝ → E) p :
    odeFamily hab A x₀ f p ⟨a, le_rfl, hab⟩ = x₀ p :=
  ParametricODE.solution_initial hab (pathFamily A p) (x₀ p) (pathFamily f p)

end ODE

end

end NavierStokes.SmoothPathFamily
