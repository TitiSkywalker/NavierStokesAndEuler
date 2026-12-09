module

public import NavierStokes.SmoothPathFamily
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Tactic.Linarith.Lemmas

@[expose] public section

/-!
# Joint parameter and current-time smoothness for linear ODE solutions

A fixed-interval solution is reparametrized from `[a,t]` onto `[0,1]`, with
`(p,t)` as its parameter. Evaluation at the fixed endpoint `1` is bounded
linear on the path space. A compact tube argument supplies genuinely open
coefficient neighborhoods, including when `t` is an original endpoint.

The reparametrized solution is a locally smooth extension of the original
solution on the prescribed closed interval. We do not assert smoothness of
the original clamped extension outside that interval.
-/

namespace NavierStokes.JointODE

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

universe u

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

/-- The actual extension constructed by the Volterra inverse, jointly indexed. -/
noncomputable def actualSolution (hab : a ≤ b) (A : P × ℝ → E →L[ℝ] E)
    (x₀ : P → E) (f : P × ℝ → E) (z : P × ℝ) : E :=
  ParametricODE.solutionExtension hab (SmoothPathFamily.pathFamily A z.1) (x₀ z.1)
    (SmoothPathFamily.pathFamily f z.1) z.2

/-- The affine time change from the unit interval to `[a,t]`. -/
noncomputable def affineTime (a t s : ℝ) : ℝ := a + s * (t - a)

@[simp] theorem affineTime_zero a t : affineTime a t 0 = a := by
  simp [affineTime]

@[simp] theorem affineTime_one a t : affineTime a t 1 = t := by
  simp [affineTime]

theorem affineTime_mem {t s} (ht : t ∈ Icc a b) (hs : s ∈ Icc (0 : ℝ) 1) :
    affineTime a t s ∈ Icc a b := by
  have hta : 0 ≤ t - a := sub_nonneg.2 ht.1
  have hlo : 0 ≤ s * (t - a) := mul_nonneg hs.1 hta
  have hhi : s * (t - a) ≤ t - a := mul_le_of_le_one_left hta hs.2
  unfold affineTime
  constructor <;> linarith [ht.2]

/-- `(p,t,s)` is sent to the original coefficient argument `(p,a+s(t-a))`. -/
noncomputable def timeMap (a : ℝ) (w : (P × ℝ) × ℝ) : P × ℝ :=
  (w.1.1, affineTime a w.1.2 w.2)

theorem contDiff_timeMap a : ContDiff ℝ ∞ (timeMap (P := P) a) :=
  contDiff_fst.fst.prodMk
    (contDiff_const.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_const)))

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Both the linear coefficient and the source acquire the time-change factor. -/
noncomputable def rescale (a : ℝ) (F : P × ℝ → W) (w : (P × ℝ) × ℝ) : W :=
  (w.1.2 - a) • F (timeMap a w)

theorem rescale_contDiffOn {U} {V}
    {Q} {S} (F : P × ℝ → W)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    (hmap : MapsTo (timeMap a) (Q ×ˢ S) (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (rescale a F) (Q ×ˢ S) :=
  (contDiff_fst.snd.sub contDiff_const).contDiffOn.smul
    (hF.comp (contDiff_timeMap a).contDiffOn hmap)

omit [NormedSpace ℝ P] in
theorem rescale_slice_continuousOn {U} (F : P × ℝ → W)
    (hF : ContinuousOn F (U ×ˢ Icc a b)) {z} (hz : z ∈ U ×ˢ Icc a b) :
    ContinuousOn (fun s => rescale a F (z, s)) (Icc (0 : ℝ) 1) := (continuousOn_const (c := z.2 - a)).smul (hF.comp (continuousOn_const.prodMk (continuous_const.add (continuous_id.mul continuous_const) : Continuous (affineTime a z.2)).continuousOn)
      (fun s hs => ⟨hz.1, affineTime_mem hz.2 hs⟩) : ContinuousOn (fun s : ℝ => F (z.1, affineTime a z.2 s)) (Icc (0 : ℝ) 1))

/-- A new solution on the fixed unit interval, evaluated at its fixed right endpoint. -/
noncomputable def reparamSolution (a : ℝ) (A : P × ℝ → E →L[ℝ] E)
    (x₀ : P → E) (f : P × ℝ → E) (z : P × ℝ) : E :=
  SmoothPathFamily.odeFamily (a := 0) (b := 1) zero_le_one
    (rescale a A) (x₀ ·.1) (rescale a f) z ⟨1, zero_le_one, le_rfl⟩

/-- This representative is smooth on a genuine open neighborhood of every
point of the original closed parameter/time domain. -/
theorem reparamSolution_contDiffAt U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    A x₀ (f : P × ℝ → E)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {z} (hz : z ∈ U ×ˢ Icc a b) :
    ContDiffAt ℝ ∞ (reparamSolution a A x₀ f) z := by
  let Ω : Set ((P × ℝ) × ℝ) := (timeMap a) ⁻¹' (U ×ˢ V)
  obtain ⟨Q, S, hQ, hS, hzQ, hIS, hQS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ((hU.prod hV).preimage (contDiff_timeMap a).continuous : IsOpen Ω) (show ({z} : Set (P × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ Ω by
        rintro ⟨q, s⟩ ⟨hq, hs⟩
        have hqz : q = z := mem_singleton_iff.1 hq
        subst q
        exact ⟨hz.1, hI (affineTime_mem hz.2 hs)⟩)
  have hC : z ∈ Q := hzQ (mem_singleton z)
  have hB : MapsTo (timeMap a) (Q ×ˢ S) (U ×ˢ V) := hQS
  exact (((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))).comp_contDiffOn (SmoothPathFamily.contDiffOn_odeFamily_of_joint
          (a := 0) (b := 1) zero_le_one Q S hQ hS hIS
          (rescale a A) (x₀ ·.1) (rescale a f)
          (rescale_contDiffOn A hA hB) (show ContDiffOn ℝ ∞ (fun q => x₀ q.1) Q by
              apply hx₀.comp contDiffOn_fst
              intro q hq
              exact (hB (show (q, (0 : ℝ)) ∈ Q ×ˢ S from
                ⟨hq, hIS ⟨le_rfl, zero_le_one⟩⟩)).1) (rescale_contDiffOn f hf hB))) z hC).contDiffAt (hQ.mem_nhds hC)

omit [NormedSpace ℝ P] in
/-- Uniqueness identifies the fixed-unit-interval construction with the actual
Volterra solution at every parameter and every time in the closed interval. -/
theorem reparamSolution_eq_actualSolution (hab : a ≤ b) {U}
    A x₀ (f : P × ℝ → E)
    (hA : ContinuousOn A (U ×ˢ Icc a b)) (hf : ContinuousOn f (U ×ˢ Icc a b))
    {z} (hz : z ∈ U ×ˢ Icc a b) :
    reparamSolution a A x₀ f z = actualSolution hab A x₀ f z := by
  let B : ℝ → E →L[ℝ] E := fun s => rescale a A (z, s)
  let g : ℝ → E := fun s => rescale a f (z, s)
  let y : ℝ → E := ParametricODE.solutionExtension (a := 0) (b := 1) zero_le_one
    (SmoothPathFamily.pathFamily (rescale a A) z) (x₀ z.1)
    (SmoothPathFamily.pathFamily (rescale a f) z)
  let w : ℝ → E := fun s => actualSolution hab A x₀ f (z.1, affineTime a z.2 s)
  have hB : ContinuousOn B (Icc (0 : ℝ) 1) := rescale_slice_continuousOn A hA hz
  have h1 := (TangentODE.linear_solution_unique zero_le_one B g hB (show ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt y (B s (y s) + g s) s by
      intro s hs
      simpa [SmoothPathFamily.pathFamily_apply (rescale a A) z (hB.domRestrict : Continuous (fun s : Icc (0 : ℝ) 1 => rescale a A (z, s))),
        SmoothPathFamily.pathFamily_apply (rescale a f) z ((rescale_slice_continuousOn f hf hz : ContinuousOn g (Icc (0 : ℝ) 1)).domRestrict : Continuous (fun s : Icc (0 : ℝ) 1 => rescale a f (z, s)))] using (ParametricODE.solutionExtension_hasDerivAt (a := 0) (b := 1) zero_le_one
            (SmoothPathFamily.pathFamily (rescale a A) z) (x₀ z.1)
            (SmoothPathFamily.pathFamily (rescale a f) z) ⟨s, hs⟩)) (show ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt w (B s (w s) + g s) s by
      intro s hs
      simpa [w, B, g, rescale, timeMap, comp_def,
        _root_.smul_apply, smul_add] using (((fun hab {U : Set P}
            A x₀ f
            (hA : ContinuousOn A (U ×ˢ Icc a b)) (hf : ContinuousOn f (U ×ˢ Icc a b))
            {p : P} (hp : p ∈ U) {t : ℝ} (ht : t ∈ Icc a b) ↦ show HasDerivAt (fun s => actualSolution hab A x₀ f (p, s))
              (A (p, t) (actualSolution hab A x₀ f (p, t)) + f (p, t)) t by
              unfold actualSolution
              simpa [SmoothPathFamily.pathFamily_apply A p (SmoothPathFamily.slice_continuous hA hp),
                SmoothPathFamily.pathFamily_apply f p (SmoothPathFamily.slice_continuous hf hp)] using (ParametricODE.solutionExtension_hasDerivAt hab
                    (SmoothPathFamily.pathFamily A p) (x₀ p) (SmoothPathFamily.pathFamily f p) ⟨t, ht⟩)) hab A x₀ f hA hf hz.1
            (affineTime_mem hz.2 hs)).scomp s ((fun (a t s : ℝ) ↦ show HasDerivAt (affineTime a t) (t - a) s by
                change HasDerivAt (fun r => a + r * (t - a)) (t - a) s
                simpa using ((hasDerivAt_id s).mul_const (t - a)).const_add a) a z.2 s))) (show y 0 = w 0 by
      change x₀ z.1 + (∫ s in (0 : ℝ)..0,
        ParametricODE.extend zero_le_one
          (ParametricODE.applyCoefficient (SmoothPathFamily.pathFamily (rescale a A) z)
            (ParametricODE.solution zero_le_one
              (SmoothPathFamily.pathFamily (rescale a A) z) (x₀ z.1)
              (SmoothPathFamily.pathFamily (rescale a f) z)) +
            SmoothPathFamily.pathFamily (rescale a f) z) s) = w 0
      simp [intervalIntegral.integral_same, add_zero, w, affineTime_zero,
        (fun (hab : a ≤ b) A
        x₀ (f : P × ℝ → E) p ↦ show actualSolution hab A x₀ f (p, a) = x₀ p by
            simp [actualSolution, ParametricODE.solutionExtension,
              intervalIntegral.integral_same, add_zero])])) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have hy1 : y 1 = reparamSolution a A x₀ f z :=
    ParametricODE.solutionExtension_coe zero_le_one _ _ _ ⟨1, zero_le_one, le_rfl⟩
  rw [hy1] at h1
  simpa [w, affineTime_one, Prod.mk.eta] using h1

end

end NavierStokes.JointODE
