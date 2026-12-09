module

public import NavierStokes.CauchyRestriction
public import NavierStokes.CompactSmoothFamily
public import NavierStokes.VolterraParity
public import Aesop.BuiltinRules
public import Init.BinderPredicates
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
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import NavierStokes.NilpotentVolterra
open Metric

@[expose] public section

/-!
# Radial smoothness for the actual regular Volterra integral

The radial integral gains one real derivative, including at the origin.
The intended bootstrap uses bounded parameter-derivative operators between
nested complex disks; no analyticity in the radial variable is assumed.

The radial domain is an open symmetric interval. In particular these results
do not identify the clamped extension of a positive path with a smooth
extension across zero.
-/

noncomputable section

namespace NavierStokes.VolterraRegularity

open Set Filter MeasureTheory
open scoped Topology ContDiff
open NilpotentVolterra

abbrev radialDomain (R : ℝ) : Set ℝ := ball 0 R

theorem scaled_mem_radialDomain {R r t} (hr : r ∈ radialDomain R)
    (ht : t ∈ Icc (0 : ℝ) 1) : t * r ∈ radialDomain R := by
  simp only [radialDomain, mem_ball, dist_zero_right, Real.norm_eq_abs] at hr ⊢
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg r) ht.2).trans_lt hr

section IntegralRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weightedMean_eq_of_eqOn c {R} {f g : ℝ → E}
    (hfg : EqOn f g (radialDomain R)) {r} (hr : r ∈ radialDomain R) :
    weightedMean c f r = weightedMean c g r := by
  apply intervalIntegral.integral_congr
  intro t ht
  change t ^ c • f (t * r) = t ^ c • g (t * r)
  rw [hfg (scaled_mem_radialDomain hr (by simpa [uIcc_of_le zero_le_one] using ht : t ∈ Icc (0 : ℝ) 1))]

theorem regularPrimitive_eq_of_eqOn c {R} {f g : ℝ → E}
    (hfg : EqOn f g (radialDomain R)) {r} (hr : r ∈ radialDomain R) :
    regularPrimitive c f r = regularPrimitive c g r := by
  rw [regularPrimitive, regularPrimitive, weightedMean_eq_of_eqOn c hfg hr]

variable [CompleteSpace E]

/-- The nonsingular first derivative formula is local on the radial domain.
Its proof uses a continuous extension only to invoke the already established
integral identity; the claimed function remains the original integral. -/
theorem regularPrimitive_hasDerivAt_on c {R} {f : ℝ → E}
    (hf : ContinuousOn f (radialDomain R)) {r} (hr : r ∈ radialDomain R) :
    HasDerivAt (regularPrimitive c f)
      (f r - (c : ℝ) • weightedMean c f r) r := by
  obtain ⟨a, hra, haR⟩ := exists_between (show |r| < R by
      simpa [radialDomain, mem_ball,
      dist_zero_right, Real.norm_eq_abs] using hr)
  have ha : 0 < a := (abs_nonneg r).trans_lt hra
  let clip : ℝ → ℝ := fun x => max (-a) (min a x)
  let g : ℝ → E := fun x => f (clip x)
  have hg : Continuous g := hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id) : Continuous clip) (fun x ↦ show clip x ∈ radialDomain R by
      simpa [radialDomain, mem_ball, dist_zero_right, Real.norm_eq_abs] using
        (abs_le.2 ⟨(le_max_left _ _ : -a ≤ clip x), (max_le (by linarith) (min_le_left _ _) : clip x ≤ a)⟩).trans_lt haR)
  have hfg : EqOn f g (radialDomain a) := by
    intro x hx
    simp [g, (show EqOn clip id (radialDomain a) by
        intro x hx
        rcases abs_lt.1 (show |x| < a by
            simpa [radialDomain, mem_ball,
            dist_zero_right, Real.norm_eq_abs] using hx) with ⟨hlo, hhi⟩
        simp [clip, min_eq_right hhi.le, max_eq_right hlo.le, id_eq]) hx, id_eq]
  have hA : r ∈ radialDomain a := by aesop
  have hd := (regularPrimitive_hasDerivAt c hg r).congr_of_eventuallyEq (show regularPrimitive c f =ᶠ[𝓝 r] regularPrimitive c g by
      filter_upwards [isOpen_ball.mem_nhds hA] with x hx
      exact regularPrimitive_eq_of_eqOn c hfg hx)
  rw [← hfg hA, ← weightedMean_eq_of_eqOn c hfg hA] at hd
  exact hd

omit [CompleteSpace E] in
/-- The weighted mean preserves every finite radial differentiability order. -/
theorem weightedMean_contDiffOn (n : ℕ) c {R} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (radialDomain R)) :
    ContDiffOn ℝ n (weightedMean c f) (radialDomain R) := by
  induction n generalizing c f with
  | zero =>
      exact contDiffOn_zero.2 ((fun {R : ℝ} {f : ℝ → E}
       (hf : ContinuousOn f (radialDomain R)) ↦ show ContinuousOn (weightedMean c f) (radialDomain R) by
          let q : ℝ → ℝ := fun t => (projIcc 0 1 zero_le_one t : ℝ)
          rw [continuousOn_iff_continuous_domRestrict]
          apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (μ := volume)
              (f := fun (r : radialDomain R) t => t ^ c • f (q t * (r : ℝ))) ((continuous_snd.pow c).smul
                  (hf.comp_continuous (((continuous_subtype_val.comp continuous_projIcc : Continuous q).comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst) : Continuous (fun p : radialDomain R × ℝ => q p.2 * (p.1 : ℝ))) (fun p => scaled_mem_radialDomain p.1.property ((fun t ↦ ((projIcc 0 1 zero_le_one t).property : q t ∈ Icc (0 : ℝ) 1)) p.2))) : Continuous (fun p : radialDomain R × ℝ =>
                p.2 ^ c • f (q p.2 * (p.1 : ℝ)))) 0 1).congr
          intro r
          apply intervalIntegral.integral_congr
          intro t ht
          have hqt : q t = t := congrArg Subtype.val (projIcc_of_mem zero_le_one (show t ∈ Icc (0 : ℝ) 1 by simpa [uIcc_of_le zero_le_one] using ht))
          simp [hqt]) hf.continuousOn)
  | succ n ih =>
      have hA := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).1 (show ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (radialDomain R) by simpa [Nat.cast_add, Nat.cast_one] using hf)
      have hB (r : ℝ) (hr : r ∈ radialDomain R) :=
        (fun c {R : ℝ} {f : ℝ → E}
          (hf : ContinuousOn f (radialDomain R))
          (hdf : DifferentiableOn ℝ f (radialDomain R))
          (hf' : ContinuousOn (deriv f) (radialDomain R))
          {r : ℝ} (hr : r ∈ radialDomain R) ↦ show HasDerivAt (weightedMean c f) (weightedMean (c + 1) (deriv f) r) r by
            let δ : ℝ := (R - |r|) / 2
            let b : ℝ := |r| + δ
            have hrR : |r| < R := by simpa [radialDomain, mem_ball,
              dist_zero_right, Real.norm_eq_abs] using hr
            have hC : closedBall (0 : ℝ) b ⊆ radialDomain R := by
              intro x hx
              exact lt_of_le_of_lt hx (show b < R by dsimp [b, δ]; linarith)
            obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ) b).exists_bound_of_continuousOn
              (hf'.mono hC)
            have htx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
                (x : ℝ) (hx : x ∈ ball r δ) : t * x ∈ closedBall (0 : ℝ) b := by
              have hx' : |x - r| < δ := by simpa [mem_ball, Real.dist_eq] using hx
              change dist (t * x) 0 ≤ b
              rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
              exact (mul_le_of_le_one_left (abs_nonneg x) ht.2).trans (show |x| ≤ b by
                  have ht := abs_add_le (x - r) r
                  rw [sub_add_cancel] at ht
                  dsimp [b]
                  linarith)
            have hc (g : ℝ → E) (hg : ContinuousOn g (radialDomain R)) (p : ℕ)
                (x : ℝ) (hx : x ∈ radialDomain R) :
                ContinuousOn (fun t => t ^ p • g (t * x)) (Icc (0 : ℝ) 1) :=
              (continuous_id.pow p).continuousOn.smul
                (hg.comp (continuous_id.mul continuous_const).continuousOn
                  (fun t ht => scaled_mem_radialDomain hx ht))
            let u : ℝ → ℝ → E := fun x t => t ^ c • f (t * x)
            let v : ℝ → ℝ → E := fun x t => t ^ (c + 1) • deriv f (t * x)
            exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
              (μ := volume) (a := (0 : ℝ)) (b := 1) (F := u) (F' := v)
              (bound := fun _ => K) (ball_mem_nhds r (show 0 < δ by dsimp [δ]; linarith)) (show ∀ᶠ x in 𝓝 r,
                AEStronglyMeasurable (u x) (volume.restrict (uIoc (0 : ℝ) 1)) by
                  filter_upwards [isOpen_ball.mem_nhds hr] with x hx
                  simpa [uIoc_of_le zero_le_one] using
                    ((hc f hf c x hx).intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable) ((hc f hf c r hr).intervalIntegrable_of_Icc zero_le_one : IntervalIntegrable (u r) volume 0 1) (show AEStronglyMeasurable (v r) (volume.restrict (uIoc (0 : ℝ) 1)) by
                  simpa [uIoc_of_le zero_le_one] using
                    ((hc (deriv f) hf' (c + 1) r hr).intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable) (show ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
                ∀ x ∈ ball r δ, ‖v x t‖ ≤ K by
                  apply Eventually.of_forall
                  intro t ht x hx
                  have ht' : t ∈ Icc (0 : ℝ) 1 := by grind [uIoc_of_le zero_le_one, uIoc_of_le, zero_le_one]
                  dsimp [v]
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht'.1 _)]
                  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht'.1 ht'.2)).trans
                    (hK (t * x) (htx t ht' x hx)))
              (intervalIntegrable_const) (show ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
                ∀ x ∈ ball r δ, HasDerivAt (u · t) (v x t) x by
                  apply Eventually.of_forall
                  intro t ht x hx
                  have hm := hC (htx t (show t ∈ Icc (0 : ℝ) 1 by
                      have hD : t ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using ht
                      exact ⟨hD.1.le, hD.2⟩) x hx)
                  convert! ((((hdf (t * x) hm).differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt).scomp x ((hasDerivAt_id x).const_mul t)).const_smul (t ^ c) using 1
                  simp [v, mul_one, smul_smul, pow_succ])).2) c hf.continuousOn hA.1 hA.2.2.continuousOn hr
      simpa [Nat.cast_add, Nat.cast_one] using (show ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
          (weightedMean c f) (radialDomain R) by
          apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).2
          refine ⟨fun r hr => (hB r hr).differentiableAt.differentiableWithinAt, ?_, ?_⟩
          · simp
          · exact (ih (c + 1) hA.2.2).congr (fun r hr => (hB r hr).deriv))

/-- The regular Volterra integral gains one full real derivative. The domain
contains zero, so this includes the formerly singular endpoint. -/
theorem regularPrimitive_contDiffOn_succ (n : ℕ) c {R} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (radialDomain R)) :
    ContDiffOn ℝ (n + 1 : ℕ) (regularPrimitive c f) (radialDomain R) := by
  have hA (r : ℝ) (hr : r ∈ radialDomain R) :=
    regularPrimitive_hasDerivAt_on c hf.continuousOn hr
  simpa [Nat.cast_add, Nat.cast_one] using (show ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
      (regularPrimitive c f) (radialDomain R) by
      apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).2
      refine ⟨fun r hr => (hA r hr).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · exact (hf.sub (contDiffOn_const.smul (weightedMean_contDiffOn n c hf))).congr
          (fun r hr => (hA r hr).deriv))

end IntegralRegularity

section DiagonalIntegral

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

end DiagonalIntegral

section ScaleBootstrap

universe u

variable {ι : Type*} [Fintype ι]
variable {B : ℕ → Type u} [∀ j, NormedAddCommGroup (B j)]
  [∀ j, NormedSpace ℝ (B j)] [∀ j, CompleteSpace (B j)]

end ScaleBootstrap

section AlgebraScale

universe u

variable {ι : Type*} [Fintype ι]
variable {B : ℕ → Type u} [∀ j, NormedRing (B j)]
  [∀ j, NormedAlgebra ℝ (B j)] [∀ j, CompleteSpace (B j)]

/-- Entrywise version of the scale bootstrap, convenient for matrices of
continuous functions on compact parameter disks. -/
theorem algebraScale_contDiffOn (c : ι → ℕ) {R}
    (W f : ∀ j, ℝ → ι → B j) (a₀ a₁ : ∀ j, ℝ → ι → ι → B j)
    (D : ∀ j, B (j + 1) →L[ℝ] B j)
    (hW : ∀ j i, ContinuousOn (W j · i) (radialDomain R))
    (hf : ∀ j i, ContDiffOn ℝ ∞ (f j · i) (radialDomain R))
    (ha₀ : ∀ j i k, ContDiffOn ℝ ∞ (a₀ j · i k) (radialDomain R))
    (ha₁ : ∀ j i k, ContDiffOn ℝ ∞ (a₁ j · i k) (radialDomain R))
    (heq : ∀ j i, EqOn (W j · i)
      (regularPrimitive (c i) (fun r => f j r i +
        ∑ k, a₀ j r i k * W j r k + ∑ k, a₁ j r i k * D j (W (j + 1) r k)))
      (radialDomain R)) :
    ∀ j i, ContDiffOn ℝ ∞ (W j · i) (radialDomain R) := by
  intro j i
  exact contDiffOn_infty.2 (fun n => (show ∀ n : ℕ, ∀ j i,
      ContDiffOn ℝ n (W j · i) (radialDomain R) by
      intro n
      induction n with
      | zero =>
          intro j i
          exact contDiffOn_zero.2 (hW j i)
      | succ n ih =>
          intro j i
          exact (regularPrimitive_contDiffOn_succ n (c i)
            (((contDiffOn_infty.1 (hf j i) n).add (show ContDiffOn ℝ n (fun r => ∑ k, a₀ j r i k * W j r k)
              (radialDomain R) by
                apply ContDiffOn.sum
                intro k _
                exact (contDiffOn_infty.1 (ha₀ j i k) n).mul (ih j k))).add (show ContDiffOn ℝ n (fun r => ∑ k, a₁ j r i k * D j (W (j + 1) r k))
              (radialDomain R) by
                apply ContDiffOn.sum
                intro k _
                exact (contDiffOn_infty.1 (ha₁ j i k) n).mul
                  ((D j).contDiff.comp_contDiffOn (ih (j + 1) k))))).congr (heq j i)) n j i)

end AlgebraScale

section CompactEvaluation

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Evaluation commutes with the actual radial integral when its source is
continuous on the radial domain. -/
theorem regularPrimitive_evaluate c {R} {f : ℝ → C(K, E)}
    (hf : ContinuousOn f (radialDomain R)) {r} (hr : r ∈ radialDomain R) z :
    regularPrimitive c f r z = regularPrimitive c (f · z) r := by
  simp [regularPrimitive, ContinuousMap.smul_apply]
  congr 1
  exact ((ContinuousMap.evalCLM ℝ z).intervalIntegral_comp_comm (((continuous_id.pow c).continuousOn.smul
      (hf.comp (continuous_id.mul continuous_const).continuousOn
        (fun t ht => scaled_mem_radialDomain hr ht)) : ContinuousOn (fun t => t ^ c • f (t * r)) (Icc (0 : ℝ) 1)).intervalIntegrable_of_Icc zero_le_one : IntervalIntegrable (fun t => t ^ c • f (t * r)) volume 0 1)).symm

end CompactEvaluation

theorem radialDomain_subset_Icc R : radialDomain R ⊆ Icc (-R) R := by
  intro r hr
  have h : |r| < R := by simpa [radialDomain, mem_ball,
    dist_zero_right, Real.norm_eq_abs] using hr
  exact ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

/-- Continuous global parameterization of the trace. Only its restriction
to the open radial domain will be asserted to be smooth. -/
noncomputable def radiusProjection (R : ℝ) (hR : 0 ≤ R) (r : ℝ) : Icc (-R) R :=
  projIcc (-R) R (by linarith) r

theorem radiusProjection_eq R hR {r} (hr : r ∈ Icc (-R) R) :
    (radiusProjection R hR r : ℝ) = r := congrArg Subtype.val (projIcc_of_mem (by linarith : -R ≤ R) hr)

section ActualField

open VolterraAnalyticBounds CauchyRestriction

/-- A continuous parameter-disk curve formed from the actual field. The
projection only defines values outside the radial interval; it is the
identity everywhere used in the regularity theorem. -/
noncomputable def fieldDiskCurve (R : ℝ) (hR : 0 ≤ R) {U : Set ℂ}
    (W : Field)
    (hW : ContinuousOn (fun p => W p.1 p.2) (Icc (-R) R ×ˢ U))
    (center : ℂ) (ρ : ℝ) (hDisk : closedBall center ρ ⊆ U)
    (r : ℝ) (i : Fin 6) : C(Disk center ρ, ℂ) where
  toFun z := W (radiusProjection R hR r) z i
  continuous_toFun :=
    (continuous_apply i).comp
      (hW.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun z => ⟨(radiusProjection R hR r).property, hDisk z.property⟩))

theorem fieldDiskCurve_apply R hR {U}
    W
    (hW : ContinuousOn (fun p => W p.1 p.2) (Icc (-R) R ×ˢ U))
    center ρ hDisk
    {r} (hr : r ∈ Icc (-R) R) i z :
    fieldDiskCurve R hR W hW center ρ hDisk r i z = W r z i := by
  change W (radiusProjection R hR r) z i = W r z i
  rw [radiusProjection_eq R hR hr]

end ActualField

section ParameterJets

open CauchyRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Iterated Cauchy differentiation spends one disk gap at each step. -/
noncomputable def cauchyJetCurve (center : ℂ) (ρ : ℕ → ℝ)
    (hρ : ∀ j, ρ j < ρ (j + 1))
    (V : ∀ j, ℝ → C(Disk center (ρ j), E)) :
    ℕ → ∀ j, ℝ → C(Disk center (ρ j), E)
  | 0, j, r => V j r
  | k + 1, j, r => derivativeCLM center (hρ j)
      (cauchyJetCurve center ρ hρ V k (j + 1) r)

/-- All parameter jets are smooth functions of the real radial variable.
The assertion follows from bounded operators and does not posit mixed
regularity of the original field. -/
theorem parameterJets_radial_contDiffOn center (ρ : ℕ → ℝ)
    (hρ : ∀ j, ρ j < ρ (j + 1))
    (V : ∀ j, ℝ → C(Disk center (ρ j), E)) {S} {U}
    (hU : IsOpen U) (hDisk : ∀ j, closedBall center (ρ j) ⊆ U)
    (F : ℝ → ℂ → E) (hF : ∀ r ∈ S, DifferentiableOn ℂ (F r) U)
    (hV : ∀ j r, r ∈ S → ∀ z, V j r z = F r z)
    (hs : ∀ j, ContDiffOn ℝ ∞ (V j) S) k j (z : Disk center (ρ j)) :
    ContDiffOn ℝ ∞ (fun r => iteratedDeriv k (F r) z) S := by
  apply ((ContinuousMap.evalCLM ℝ z).contDiff.comp_contDiffOn
    ((fun center ρ
      hρ
      V {S : Set ℝ} {n : WithTop ℕ∞}
      (hV : ∀ j, ContDiffOn ℝ n (V j) S) ↦ show ∀ k j, ContDiffOn ℝ n (cauchyJetCurve center ρ hρ V k j) S by
        intro k
        induction k with
        | zero => exact hV
        | succ k ih =>
            intro j
            apply ((derivativeCLM (E := E) center (hρ j)).restrictScalars ℝ).contDiff.comp_contDiffOn (ih (j + 1))) center ρ hρ V hs k j)).congr
  intro r hr
  exact ((fun center ρ
      hρ
      V {S : Set ℝ} {U : Set ℂ}
      (hU : IsOpen U) (hDisk : ∀ j, closedBall center (ρ j) ⊆ U)
      (F : ℝ → ℂ → E) (hF : ∀ r ∈ S, DifferentiableOn ℂ (F r) U)
      (hV : ∀ j r, r ∈ S → ∀ z : Disk center (ρ j), V j r z = F r z) ↦ show ∀ k j r, r ∈ S → ∀ z,
        cauchyJetCurve center ρ hρ V k j r z = iteratedDeriv k (F r) z by
      intro k
      induction k with
      | zero => simpa [cauchyJetCurve, iteratedDeriv_zero] using hV
      | succ k ih =>
          intro j r hr z
          have hd := ((fun {U : Set ℂ} hU {F : ℂ → E}
              (hF : DifferentiableOn ℂ F U) k ↦ show DifferentiableOn ℂ (iteratedDeriv k F) U by
              induction k with
              | zero => simpa [iteratedDeriv_zero] using hF
              | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv hU) hU (hF r hr) k).mono (hDisk (j + 1))
          simpa [cauchyJetCurve, iteratedDeriv_succ] using
            derivativeCLM_apply_of_eq center (hρ j)
            (cauchyJetCurve center ρ hρ V k (j + 1) r) (iteratedDeriv k (F r))
            (DiffContOnCl.mk_ball (hd.mono ball_subset_closedBall) hd.continuousOn)
            (ih (j + 1) r hr) z) center ρ hρ V hU hDisk F hF hV k j r hr z).symm

theorem real_iteratedDeriv_contDiffOn {G} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S} (hS : IsOpen S) {f : ℝ → G} (hf : ContDiffOn ℝ ∞ f S) n :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) S := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen hS (by simp)

end ParameterJets

section SmoothInputs

open VolterraAnalyticBounds CauchyRestriction CompactSmoothFamily

/-- Regularity assumptions on the input coefficients only. The forcing
and all matrix entries are jointly smooth in the real radial variable
and the two real coordinates of the complex parameter. -/
structure SmoothCoefficientData (R : ℝ) (U : Set ℂ)
    (A₀ A₁ : Coeff) (f : Field) : Prop where
  forcing : ∀ i, ContDiffOn ℝ ∞ (fun p => f p.1 p.2 i) (radialDomain R ×ˢ U)
  zeroth : ∀ i k, ContDiffOn ℝ ∞ (fun p => A₀ p.1 p.2 i k) (radialDomain R ×ˢ U)
  first : ∀ i k, ContDiffOn ℝ ∞ (fun p => A₁ p.1 p.2 i k) (radialDomain R ×ˢ U)

/-- The smooth disk-valued inputs required by the bootstrap are constructed
from the actual jointly smooth coefficient entries. -/
theorem symmetric_solution_disk_curves_of_smooth_coefficients
    {R} hR {U} (hU : IsOpen U)
    {A₀ A₁} {f W}
    (hW : VolterraParity.IsSymmetricIntegralSolution R U A₀ A₁ f W)
    (hdata : SmoothCoefficientData R U A₀ A₁ f)
    center (ρ : ℕ → ℝ) (hρ : ∀ j, ρ j < ρ (j + 1))
    (hDisk : ∀ j, closedBall center (ρ j) ⊆ U) :
    ∀ j i, ContDiffOn ℝ ∞
      (fieldDiskCurve R hR W hW.jointly_continuous center (ρ j) (hDisk j) · i)
      (radialDomain R) := by
  let b := fun j r i => family (closedBall center (ρ j))
    (fun p => f p.1 p.2 i) r
  let a₀ := fun j r i k => family (closedBall center (ρ j))
    (fun p => A₀ p.1 p.2 i k) r
  let a₁ := fun j r i k => family (closedBall center (ρ j))
    (fun p => A₁ p.1 p.2 i k) r
  apply (fun {R : ℝ} hR {U : Set ℂ} {A₀ A₁ : Coeff} {f W : Field}
      (hW : VolterraParity.IsSymmetricIntegralSolution R U A₀ A₁ f W)
      center (ρ : ℕ → ℝ) (hρ : ∀ j, ρ j < ρ (j + 1))
      (hDisk : ∀ j, closedBall center (ρ j) ⊆ U)
      (b : ∀ j, ℝ → Fin 6 → C(Disk center (ρ j), ℂ))
      (a₀ a₁ : ∀ j, ℝ → Fin 6 → Fin 6 → C(Disk center (ρ j), ℂ))
      (hb : ∀ j i, ContDiffOn ℝ ∞ (b j · i) (radialDomain R))
      (ha₀ : ∀ j i k, ContDiffOn ℝ ∞ (a₀ j · i k) (radialDomain R))
      (ha₁ : ∀ j i k, ContDiffOn ℝ ∞ (a₁ j · i k) (radialDomain R))
      (hE : ∀ j r, r ∈ radialDomain R → ∀ i (z : Disk center (ρ j)), b j r i z = f r z i)
      (hB : ∀ j r, r ∈ radialDomain R → ∀ i k (z : Disk center (ρ j)),
        a₀ j r i k z = A₀ r z i k)
      (hC : ∀ j r, r ∈ radialDomain R → ∀ i k (z : Disk center (ρ j)),
        a₁ j r i k z = A₁ r z i k) ↦ show ∀ j i, ContDiffOn ℝ ∞
        (fieldDiskCurve R hR W hW.jointly_continuous center (ρ j) (hDisk j) · i)
        (radialDomain R) by
      let V := fun j r i =>
        fieldDiskCurve R hR W hW.jointly_continuous center (ρ j) (hDisk j) r i
      let D := fun j => (derivativeCLM (E := ℂ) center (hρ j)).restrictScalars ℝ
      have hV (j : ℕ) (i : Fin 6) : Continuous (V j · i) :=
        (fun {U : Set ℂ}
       hW
       ρ (hDisk : closedBall center ρ ⊆ U) i ↦ show Continuous (fieldDiskCurve R hR W hW center ρ hDisk · i) by
            apply ContinuousMap.continuous_of_continuous_uncurry
            exact (continuous_apply i).comp
              (hW.comp_continuous
                (((continuous_subtype_val.comp ((continuous_projIcc (h := by linarith) : Continuous (radiusProjection R hR)))).comp continuous_fst).prodMk
                  (continuous_subtype_val.comp continuous_snd))
                (fun p => ⟨(radiusProjection R hR p.1).property, hDisk p.2.property⟩))) hW.jointly_continuous (ρ j) (hDisk j) i
      have hA (j : ℕ) (r : ℝ) (hr : r ∈ radialDomain R) (i : Fin 6)
          (z : Disk center (ρ j)) : V j r i z = W r z i :=
        fieldDiskCurve_apply R hR W hW.jointly_continuous center (ρ j) (hDisk j)
          (radialDomain_subset_Icc R hr) i z
      let g := fun j r i => b j r i + ∑ k, a₀ j r i k * V j r k +
        ∑ k, a₁ j r i k * D j (V (j + 1) r k)
      apply algebraScale_contDiffOn exponent V b a₀ a₁ D
        (fun j i => (hV j i).continuousOn) hb ha₀ ha₁
      intro j i r hr
      apply ContinuousMap.ext
      intro z
      rw [regularPrimitive_evaluate (exponent i) ((fun j i ↦ show ContinuousOn (g j · i) (radialDomain R) by
          apply ContinuousOn.add
          · exact (hb j i).continuousOn.add (continuousOn_finsetSum _
              (fun k _ => (ha₀ j i k).continuousOn.mul (hV j k).continuousOn))
          · exact continuousOn_finsetSum _ (fun k _ => (ha₁ j i k).continuousOn.mul
              ((D j).continuous.comp (hV (j + 1) k)).continuousOn)) j i) hr z]
      have hD := congrArg (fun v => v i)
        (hW.integral_equation r (radialDomain_subset_Icc R hr) z (hDisk j z.property))
      change W r z i = regularPrimitive (exponent i)
        (NilpotentVolterra.equationRHS A₀ A₁ f W · z i) r at hD
      exact (hA j r hr i z).trans (hD.trans
        (regularPrimitive_eq_of_eqOn (exponent i) (fun s hs => ((fun j r (hr : r ∈ radialDomain R) i
          z ↦ show g j r i z = equationRHS A₀ A₁ f W r z i by
            simp [g, ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
              equationRHS, matrixAction, parameterDeriv, Pi.add_apply,
              Matrix.mulVec, dotProduct]
            simp [hE j r hr, hB j r hr, hC j r hr, hA j r hr, (fun j r (hr : r ∈ radialDomain R) i
              z ↦ show D j (V (j + 1) r i) z = deriv (fun w => W r w i) z by
                have hd := (hW.parameter_holomorphic r (radialDomain_subset_Icc R hr) i).mono (hDisk (j + 1))
                exact derivativeCLM_apply_of_eq center (hρ j) (V (j + 1) r i)
                  (fun w => W r w i)
                  (DiffContOnCl.mk_ball (hd.mono ball_subset_closedBall) hd.continuousOn)
                  (hA (j + 1) r hr i) z) j r hr,
              add_assoc]) j s hs i z).symm) hr))) hR hW center ρ hρ hDisk b a₀ a₁
  · intro j i
    exact contDiffOn_family_of_joint _ _ _ isOpen_ball hU (hDisk j) _ (hdata.forcing i)
  · intro j i k
    exact contDiffOn_family_of_joint _ _ _ isOpen_ball hU (hDisk j) _ (hdata.zeroth i k)
  · intro j i k
    exact contDiffOn_family_of_joint _ _ _ isOpen_ball hU (hDisk j) _ (hdata.first i k)
  · intro j r hr i z
    exact family_apply_of_joint _ (hDisk j) _ (hdata.forcing i).continuousOn hr z
  · intro j r hr i k z
    exact family_apply_of_joint _ (hDisk j) _ (hdata.zeroth i k).continuousOn hr z
  · intro j r hr i k z
    exact family_apply_of_joint _ (hDisk j) _ (hdata.first i k).continuousOn hr z

/-- An explicit sequence of interior radii, with infinitely many positive
gaps before the boundary of the available parameter neighborhood. -/
noncomputable def interiorRadii (δ : ℝ) (j : ℕ) : ℝ := δ - δ / ((j : ℝ) + 2)

theorem interiorRadii_pos {δ} (hδ : 0 < δ) j : 0 < interiorRadii δ j := by
  apply sub_pos.2
  apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)).2
  have hp : 0 ≤ δ * (j : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg j)
  linarith

theorem interiorRadii_lt {δ} (hδ : 0 < δ) j : interiorRadii δ j < δ := sub_lt_self _ (div_pos hδ (by positivity))

theorem interiorRadii_increasing {δ} (hδ : 0 < δ) j :
    interiorRadii δ j < interiorRadii δ (j + 1) := sub_lt_sub_left (show δ / (((j + 1 : ℕ) : ℝ) + 2) < δ / ((j : ℝ) + 2) by
      apply div_lt_div_of_pos_left hδ (by positivity)
      simp only [Nat.cast_add, Nat.cast_one]
      linarith) δ

theorem interiorRadii_subset {δ} (hδ : 0 < δ) center {U : Set ℂ}
    (hball : ball center δ ⊆ U) j :
    closedBall center (interiorRadii δ j) ⊆ U :=
  (closedBall_subset_ball (interiorRadii_lt hδ j)).trans hball

/-- The nested disks can always be selected inside an open parameter
domain. Thus every actual parameter jet is radially smooth at every
parameter point, with no auxiliary disk-family hypothesis. -/
theorem symmetric_solution_parameterJets_radial_contDiffOn_local
    {R} (hR : 0 ≤ R) {U} (hU : IsOpen U)
    {A₀ A₁} {f W}
    (hW : VolterraParity.IsSymmetricIntegralSolution R U A₀ A₁ f W)
    (hdata : SmoothCoefficientData R U A₀ A₁ f)
    {z} (hz : z ∈ U) k i :
    ContDiffOn ℝ ∞ (fun r => iteratedDeriv k (fun w => W r w i) z)
      (radialDomain R) := by
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hz)
  let z₀ : Disk z (interiorRadii δ 0) :=
    ⟨z, mem_closedBall_self (interiorRadii_pos hδ 0).le⟩
  exact (fun {R : ℝ} hR {U : Set ℂ} (hU : IsOpen U)
      {A₀ A₁ : Coeff} {f W : Field}
      (hW : VolterraParity.IsSymmetricIntegralSolution R U A₀ A₁ f W)
      (hdata : SmoothCoefficientData R U A₀ A₁ f)
      center ρ (hρ : ∀ j, ρ j < ρ (j + 1))
      (hA : ∀ j, closedBall center (ρ j) ⊆ U)
      (k j : ℕ) i (z : Disk center (ρ j)) ↦ show ContDiffOn ℝ ∞ (fun r => iteratedDeriv k (fun w => W r w i) z)
        (radialDomain R) by
      let V := fun j r => fieldDiskCurve R hR W hW.jointly_continuous center (ρ j) (hA j) r i
      apply parameterJets_radial_contDiffOn center ρ hρ V hU hA (fun r w => W r w i)
      · intro r hr
        exact hW.parameter_holomorphic r (radialDomain_subset_Icc R hr) i
      · intro j r hr z
        exact fieldDiskCurve_apply R hR W hW.jointly_continuous center (ρ j) (hA j)
          (radialDomain_subset_Icc R hr) i z
      · intro j
        exact symmetric_solution_disk_curves_of_smooth_coefficients hR hU hW hdata
          center ρ hρ hA j i) hR hU hW hdata z
    (interiorRadii δ) (interiorRadii_increasing hδ) (interiorRadii_subset hδ z hB) k 0 i z₀

end SmoothInputs

end NavierStokes.VolterraRegularity

end
