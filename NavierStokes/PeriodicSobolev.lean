module

public import NavierStokes.PeriodicUniqueness
public import Aesop.BuiltinRules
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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A concrete periodic H³ supremum bound

Coordinate fundamental-theorem-of-calculus estimates are iterated over the
unit cube. All derivatives below are the ordinary Frechet coordinate
derivatives on `ProblemStatement.Space`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology InnerProductSpace

namespace NavierStokes.PeriodicSobolev
open scoped BigOperators ContDiff Topology InnerProductSpace

open ProblemStatement PeriodicIntegration

private theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by aesop

def replaceCoord (i : Fin 3) (x : Space) (s : ℝ) : Space :=
  x + (s - x i) • coordinateVector i

@[simp] theorem replaceCoord_apply i j x s :
    replaceCoord i x s j = if j = i then s else x j := by simp [replaceCoord, coordinateVector]; grind [replaceCoord, coordinateVector]

@[simp] theorem replaceCoord_self i x :
    replaceCoord i x (x i) = x := by simp [replaceCoord]

theorem continuous_replaceCoord i :
    Continuous (fun z : Space × ℝ => replaceCoord i z.1 z.2) :=
  continuous_fst.add ((continuous_snd.sub
    ((EuclideanSpace.proj i).continuous.comp continuous_fst)).smul continuous_const)

/-- Unit interval averaging after replacing one coordinate. -/
def average (i : Fin 3) (h : Space → ℝ) (x : Space) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1, h (replaceCoord i x s)

theorem average_eq_interval i h x :
    average i h x = ∫ s in (0 : ℝ)..1, h (replaceCoord i x s) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))).symm

theorem continuous_average {h} (hh : Continuous h) i :
    Continuous (average i h) :=
  continuous_parametric_integral_of_continuous
    (f := fun x s => h (replaceCoord i x s)) (hh.comp (continuous_replaceCoord i)) isCompact_Icc

theorem average_mono_on_curve {h k} (hh : Continuous h) (hk : Continuous k)
    i x
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, h (replaceCoord i x s) ≤ k (replaceCoord i x s)) :
    average i h x ≤ average i k x := by
  have hc : Continuous (replaceCoord i x) :=
    (continuous_replaceCoord i).comp (continuous_const.prodMk continuous_id)
  exact setIntegral_mono_on (hh.comp hc).integrableOn_Icc (hk.comp hc).integrableOn_Icc
    measurableSet_Icc hle

theorem average_add {h k} (hh : Continuous h) (hk : Continuous k)
    i x :
    average i (fun y => h y + k y) x = average i h x + average i k x := by
  have hc : Continuous (replaceCoord i x) :=
    (continuous_replaceCoord i).comp (continuous_const.prodMk continuous_id)
  exact integral_add (hh.comp hc).integrableOn_Icc (hk.comp hc).integrableOn_Icc

theorem average_const_mul a h i x :
    average i (a * h ·) x = a * average i h x := integral_const_mul _ _

def sqField (f : Space → Space) (x : Space) : ℝ := ‖f x‖ ^ 2

theorem continuous_sqField {f} (hf : Continuous f) : Continuous (sqField f) :=
  hf.norm.fun_pow 2

theorem line_energy_bound {f} (hf : ContDiff ℝ ∞ f)
    i (x : Space) (hx : x i ∈ Icc (0 : ℝ) 1) :
    sqField f x ≤ 2 * (average i (sqField f) x + average i (sqField (spatialPartial i f)) x) := by
  have hc : Continuous (replaceCoord i x) :=
    (continuous_replaceCoord i).comp (continuous_const.prodMk continuous_id)
  have hd : ∀ s, HasDerivAt (fun r => f (replaceCoord i x r))
      (spatialPartial i f (replaceCoord i x s)) s := by
    intro s
    exact (hf.differentiable (by simp) (replaceCoord i x s)).hasFDerivAt.comp_hasDerivAt s
      ((fun i x s ↦ show HasDerivAt (replaceCoord i x) (coordinateVector i) s by
          convert! (hasDerivAt_const s x).add
            (((hasDerivAt_id s).sub_const (x i)).smul_const (coordinateVector i)) using 1
          simp []) i x s)
  rw [average_eq_interval, average_eq_interval]
  simpa [Function.comp_apply, replaceCoord_self, sqField, spatialPartial] using ((fun {f f' : ℝ → Space}
        (hf : Continuous f) (hf' : Continuous f')
        (hd : ∀ s, HasDerivAt f (f' s) s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) ↦ show ‖f x‖ ^ 2 ≤ 2 * ((∫ s in (0 : ℝ)..1, ‖f s‖ ^ 2) +
          ∫ s in (0 : ℝ)..1, ‖f' s‖ ^ 2) by
        have hh := (fun {f f' h : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f') (hh : Continuous h)
            (hd : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, |f' s| ≤ h s)
            {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) ↦ show f x ≤ (∫ s in (0 : ℝ)..1, f s) + ∫ s in (0 : ℝ)..1, h s by
            have hn : ∀ s, 0 ≤ h s := fun s => (abs_nonneg (f' s)).trans (hb s)
            simpa [intervalIntegral.integral_add (hf.intervalIntegrable _ _) intervalIntegrable_const] using (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
                (intervalIntegrable_const : IntervalIntegrable (fun _ => f x) volume 0 1)
                ((hf.fun_add continuous_const).intervalIntegrable _ _ :
                  IntervalIntegrable (f · + ∫ s in (0 : ℝ)..1, h s) volume 0 1)
                (fun y hy => by linarith [(show ∀ y ∈ Icc (0 : ℝ) 1,
                  f x - f y ≤ ∫ s in (0 : ℝ)..1, h s by
                    intro y hy
                    rcases le_total y x with hyx | hxy
                    · calc
                        f x - f y = ∫ s in y..x, f' s :=
                          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
                            (hf'.intervalIntegrable _ _)).symm
                        _ ≤ ∫ s in y..x, h s := intervalIntegral.integral_mono_on hyx
                          (hf'.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
                          (fun s _ => (le_abs_self _).trans (hb s))
                        _ ≤ ∫ s in (0 : ℝ)..1, h s := intervalIntegral.integral_mono_interval hy.1 hyx hx.2
                          (Eventually.of_forall hn) (hh.intervalIntegrable _ _)
                    · have heq : (∫ s in x..y, -f' s) = f x - f y := by
                        rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
                          (fun s _ => hd s) (hf'.intervalIntegrable _ _)]
                        ring
                      calc
                        f x - f y = ∫ s in x..y, -f' s := heq.symm
                        _ ≤ ∫ s in x..y, h s := intervalIntegral.integral_mono_on hxy
                          (hf'.neg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
                          (fun s _ => (neg_le_abs _).trans (hb s))
                        _ ≤ ∫ s in (0 : ℝ)..1, h s := intervalIntegral.integral_mono_interval hx.1 hxy hy.2
                          (Eventually.of_forall hn) (hh.intervalIntegrable _ _)) y hy]))) (hf.norm.fun_pow 2)
          (continuous_const.mul (hf.inner hf')) ((hf.norm.fun_pow 2).fun_add (hf'.norm.fun_pow 2))
          (fun s => (hd s).norm_sq) (fun s ↦ show |2 * ⟪f s, f' s⟫_ℝ| ≤ ‖f s‖ ^ 2 + ‖f' s‖ ^ 2 by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              have hA := abs_real_inner_le_norm (f s) (f' s)
              linarith [sq_nonneg (‖f s‖ - ‖f' s‖)]) hx
        rw [intervalIntegral.integral_add ((hf.norm.fun_pow 2).intervalIntegrable _ _)
          ((hf'.norm.fun_pow 2).intervalIntegrable _ _)] at hh
        have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
          (sq_nonneg ‖f' ·‖)
        linarith) (hf.continuous.comp hc)
      ((PeriodicUniqueness.spatial_partial_contDiff hf i).continuous.comp hc) hd hx)

theorem averaged_line_energy_bound {f} (hf : ContDiff ℝ ∞ f)
    i j (hji : j ≠ i) (x : Space) (hx : x j ∈ Icc (0 : ℝ) 1) :
    average i (sqField f) x ≤ 2 *
      (average i (average j (sqField f)) x +
        average i (average j (sqField (spatialPartial j f))) x) := by
  have hc := continuous_sqField hf.continuous
  have ha := continuous_average hc j
  have hb := continuous_average (continuous_sqField (PeriodicUniqueness.spatial_partial_contDiff hf j).continuous) j
  have hm := average_mono_on_curve hc (continuous_const.fun_mul (ha.fun_add hb)) i x
    (fun s _ => line_energy_bound hf j (replaceCoord i x s)
      (by simpa [replaceCoord_apply, ite_eq_right hji] using hx))
  rw [average_const_mul, average_add ha hb] at hm
  exact hm

theorem twice_averaged_line_energy_bound {f} (hf : ContDiff ℝ ∞ f)
    i j k (hki : k ≠ i) (hkj : k ≠ j)
    (x : Space) (hx : x k ∈ Icc (0 : ℝ) 1) :
    average i (average j (sqField f)) x ≤ 2 *
      (average i (average j (average k (sqField f))) x +
        average i (average j (average k (sqField (spatialPartial k f)))) x) := by
  have hc := continuous_sqField hf.continuous
  have ha := continuous_average (continuous_average hc k) j
  have hb := continuous_average (continuous_average (continuous_sqField (PeriodicUniqueness.spatial_partial_contDiff hf k).continuous) k) j
  have hm := average_mono_on_curve (continuous_average hc j)
    (continuous_const.fun_mul (ha.fun_add hb)) i x
    (fun s _ => averaged_line_energy_bound hf j k hkj (replaceCoord i x s)
      (by simpa [replaceCoord_apply, ite_eq_right hki] using hx))
  rw [average_const_mul, average_add ha hb] at hm
  exact hm

def cubePoint (a b c : ℝ) : Space := toSpace ![a, b, c]

/-- An explicit iterated product Lebesgue integral on the unit cube. -/
def boxIntegral (h : Space → ℝ) : ℝ :=
  ∫ a in Icc (0 : ℝ) 1, ∫ b in Icc (0 : ℝ) 1, ∫ c in Icc (0 : ℝ) 1,
    h (cubePoint a b c)

theorem boxIntegral_nonneg {h} (hh : ∀ x, 0 ≤ h x) : 0 ≤ boxIntegral h := by
  unfold boxIntegral
  apply integral_nonneg
  intro a
  apply integral_nonneg
  intro b
  apply integral_nonneg
  intro c
  exact hh _

/-- The eight mixed derivatives with each coordinate used at most once.
Every derivative here has total order at most three. -/
def mixedEnergy (f : Space → Space) : ℝ :=
  boxIntegral (sqField f) +
  boxIntegral (sqField (spatialPartial 0 f)) +
  boxIntegral (sqField (spatialPartial 1 f)) +
  boxIntegral (sqField (spatialPartial 2 f)) +
  boxIntegral (sqField (spatialPartial 1 (spatialPartial 0 f))) +
  boxIntegral (sqField (spatialPartial 2 (spatialPartial 0 f))) +
  boxIntegral (sqField (spatialPartial 2 (spatialPartial 1 f))) +
  boxIntegral (sqField (spatialPartial 2 (spatialPartial 1 (spatialPartial 0 f))))

/-- A derivative definition of the H³ energy. Every ordered coordinate
derivative of order two and three is included, as are the zeroth and all
first derivatives. The selected mixed derivatives have an extra copy;
these fixed positive multiplicities only change the choice of H³ norm. -/
def derivativeH3Energy (f : Space → Space) : ℝ :=
  mixedEnergy f +
    (∑ i, ∑ j,
      boxIntegral (sqField (spatialPartial i (spatialPartial j f)))) +
    (∑ i, ∑ j, ∑ k,
      boxIntegral (sqField (spatialPartial i (spatialPartial j (spatialPartial k f)))))

def derivativeH3Norm (f : Space → Space) : ℝ := Real.sqrt (derivativeH3Energy f)

theorem mixedEnergy_le_derivativeH3Energy f :
    mixedEnergy f ≤ derivativeH3Energy f := by
  have h2 : 0 ≤ ∑ i, ∑ j,
      boxIntegral (sqField (spatialPartial i (spatialPartial j f))) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact boxIntegral_nonneg (fun x => sq_nonneg _)
  have h3 : 0 ≤ ∑ i, ∑ j, ∑ k,
      boxIntegral (sqField (spatialPartial i (spatialPartial j (spatialPartial k f)))) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro k _
    exact boxIntegral_nonneg (fun x => sq_nonneg _)
  unfold derivativeH3Energy
  linarith

/-- A concrete H³-to-supremum estimate with the harmless numerical constant 3. -/
theorem norm_le_three_derivativeH3Norm {f}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriods f) x :
    ‖f x‖ ≤ 3 * derivativeH3Norm f := by
  have hC : ‖f x‖ ^ 2 ≤ 8 * mixedEnergy f := by
    obtain ⟨y, hy, hfy⟩ := PeriodicUniqueness.exists_cube_representative
      (fun i z => hp z i) x
    have h : ‖f y‖ ^ 2 ≤ 8 * mixedEnergy f := by
      have hd0 : ContDiff ℝ ∞ (spatialPartial 0 f) :=
        PeriodicUniqueness.spatial_partial_contDiff hf 0
      have hd1 : ContDiff ℝ ∞ (spatialPartial 1 f) :=
        PeriodicUniqueness.spatial_partial_contDiff hf 1
      have hB : ContDiff ℝ ∞ (spatialPartial 1 (spatialPartial 0 f)) :=
        PeriodicUniqueness.spatial_partial_contDiff hd0 1
      have h0 := line_energy_bound hf 0 y (hy 0)
      have h1 := averaged_line_energy_bound hf 0 1 (by decide) y (hy 1)
      have h10 := averaged_line_energy_bound hd0 0 1 (by decide) y (hy 1)
      have h2 := twice_averaged_line_energy_bound hf 0 1 2 (by decide) (by decide) y (hy 2)
      have h20 := twice_averaged_line_energy_bound hd0 0 1 2 (by decide) (by decide) y (hy 2)
      have h21 := twice_averaged_line_energy_bound hd1 0 1 2 (by decide) (by decide) y (hy 2)
      have h210 := twice_averaged_line_energy_bound hB 0 1 2 (by decide) (by decide) y (hy 2)
      simp [(fun h y ↦ show average 0 (average 1 (average 2 h)) y = boxIntegral h by
          unfold average boxIntegral
          apply integral_congr_ae
          filter_upwards with a
          apply integral_congr_ae
          filter_upwards with b
          apply integral_congr_ae
          filter_upwards with c
          congr 1
          ext i
          fin_cases i <;> simp [cubePoint])] at h2 h20 h21 h210
      change sqField f y ≤ _
      unfold mixedEnergy
      linarith
    rwa [hfy] at h
  have hE := mixedEnergy_le_derivativeH3Energy f
  have hA := (show 0 ≤ derivativeH3Energy f by
      exact ((show 0 ≤ mixedEnergy f by
          unfold mixedEnergy
          apply add_nonneg
          · apply add_nonneg
            · apply add_nonneg
              · apply add_nonneg
                · apply add_nonneg
                  · apply add_nonneg
                    · apply add_nonneg
                      · exact boxIntegral_nonneg (fun x => sq_nonneg _)
                      · exact boxIntegral_nonneg (fun x => sq_nonneg _)
                    · exact boxIntegral_nonneg (fun x => sq_nonneg _)
                  · exact boxIntegral_nonneg (fun x => sq_nonneg _)
                · exact boxIntegral_nonneg (fun x => sq_nonneg _)
              · exact boxIntegral_nonneg (fun x => sq_nonneg _)
            · exact boxIntegral_nonneg (fun x => sq_nonneg _)
          · exact boxIntegral_nonneg (fun x => sq_nonneg _))).trans (mixedEnergy_le_derivativeH3Energy f))
  have hD := Real.sq_sqrt hA
  have hs : ‖f x‖ ^ 2 ≤ (3 * derivativeH3Norm f) ^ 2 := by
    unfold derivativeH3Norm
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) ((Real.sqrt_nonneg _ : 0 ≤ derivativeH3Norm f)))).1 hs

def DerivativeH3UnboundedAtOne (u : VelocityField) : Prop :=
  ∀ M, 0 < M → ∀ δ, 0 < δ →
    ∃ t, t ∈ Ioo (1 - δ) 1 ∧ M < derivativeH3Norm (fun x => u (t, x))

/-- The candidate specification therefore entails the explicitly defined
H³ norm blow-up condition, without asserting existence of a candidate. -/
theorem candidate_derivativeH3_unbounded {u} {p}
    {f} (h : CandidateProperties u p f) : DerivativeH3UnboundedAtOne u := by
  apply (fun {u : VelocityField}
      (hu : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun x : Space => u (t, x)))
      (hp : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u) (hb : SpeedUnboundedAtOne u) ↦ show DerivativeH3UnboundedAtOne u by
      intro M hM δ hδ
      obtain ⟨t, x, ht, hx⟩ := hb (3 * M) (by positivity) (min δ 1) (lt_min hδ zero_lt_one : 0 < min δ 1)
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨(show 0 < t by have hm := min_le_right δ (1 : ℝ); linarith [ht.1]).le, ht.2⟩
      have hn := norm_le_three_derivativeH3Norm (hu t ht') (hp t ht') x
      refine ⟨t, ⟨?_, ht.2⟩, ?_⟩
      · have hm := min_le_left δ (1 : ℝ)
        linarith [ht.1]
      · linarith) ?_ h.velocity_periodic h.speed_unbounded
  intro t ht
  exact h.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x => show (t, x) ∈ preSingularDomain from ⟨ht, mem_univ x⟩)

end NavierStokes.PeriodicSobolev
