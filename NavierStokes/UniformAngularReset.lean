module

public import NavierStokes.AngularMomentReset
public import NavierStokes.OutgoingTail
public import NavierStokes.ParametricFlatFactor
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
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
public import Init.SizeOf
public import Init.Tactics
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Real

@[expose] public section

/-!
# Uniform applicability of the angular reset

The actual two-bump moment system is uniformly invertible down to `lam = 0`.
The outgoing uniform wait damps the angular-history discrepancy and its
parameter derivatives before this nonlinear repair is applied.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology
open NavierStokes.AngularMomentReset

namespace NavierStokes.UniformAngularReset
open scoped BigOperators ContDiff Topology

def lambdaRange : Set ℝ := Icc 0 (1 / 10)

theorem linearMatrix_det_ne_zero_nonneg lam (hlam : 0 ≤ lam) :
    (linearMatrix lam).det ≠ 0 := by
  rw [linearMatrix_det]
  apply mul_ne_zero
  · grind [mul_ne_zero, moment_pos]
  · apply ne_of_lt
    apply sub_neg.2
    apply exp_lt_exp.2
    unfold angularSlope pressureSlope
    linarith

theorem continuous_moment : Continuous moment := by
  apply continuousOn_univ.1
  apply continuousOn_integral_of_compact_support
    (k := Icc (-3 / 20 : ℝ) (3 / 20)) isCompact_Icc
  · exact ((continuous_exp.comp (continuous_fst.mul continuous_snd)).mul
      (template_contDiff.continuous.comp continuous_snd)).continuousOn
  · intro s y _ hy
    have hz : template y = 0 := Classical.byContradiction (fun hn => hy (template_support hn))
    simp [hz]

def linearCLM (lam : ℝ) : Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    { toFun := (linearMatrix lam).mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c => Matrix.mulVec_smul _ r c }

def linearEquivNonneg (lam : ℝ) (hlam : 0 ≤ lam) : Coeff ≃L[ℝ] Coeff :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (linearMatrix lam).mulVec
      invFun := (linearMatrix lam)⁻¹.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c => Matrix.mulVec_smul _ r c
      left_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.2 (linearMatrix_det_ne_zero_nonneg lam hlam)), Matrix.one_mulVec]
      right_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.2 (linearMatrix_det_ne_zero_nonneg lam hlam)), Matrix.one_mulVec] }

theorem linearEquivNonneg_coe lam hlam :
    (linearEquivNonneg lam hlam).toContinuousLinearMap = linearCLM lam := rfl

attribute [local simp] Pi.smul_apply

attribute [local simp] Pi.add_apply

attribute [local simp] smul_eq_mul

def quadraticCoefficientsBilin (q : Coeff) : Coeff →ₗ[ℝ] Coeff →ₗ[ℝ] Coeff where
  toFun c :=
    { toFun := fun d => ![0, q 0 * c 0 * d 0 + q 1 * c 1 * d 1]
      map_add' := fun d e => by
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := fun r d => by
        ext i
        fin_cases i <;> simp
        ring }
  map_add' c d := by
    ext e i
    fin_cases i <;> simp
    ring
  map_smul' r c := by
    ext e i
    fin_cases i <;> simp
    ring

def quadraticCoefficientMap : Coeff →ₗ[ℝ] (Coeff →L[ℝ] Coeff →L[ℝ] Coeff) where
  toFun q := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff) (F' := Coeff)).toLinearMap.comp
      (quadraticCoefficientsBilin q))
  map_add' q p := by
    apply ContinuousLinearMap.ext
    intro c
    apply ContinuousLinearMap.ext
    intro d
    ext i
    fin_cases i <;> simp [quadraticCoefficientsBilin]
    ring
  map_smul' r q := by
    apply ContinuousLinearMap.ext
    intro c
    apply ContinuousLinearMap.ext
    intro d
    ext i
    fin_cases i <;> simp [quadraticCoefficientsBilin]
    ring

/-- Both operator bounds follow from the compact parameter interval and the
proved determinant, including its nonzero value at zero. -/
theorem uniform_operator_bounds :
    ∃ β K, 0 < β ∧ 0 < K ∧ ∀ lam ∈ lambdaRange,
      ‖(linearCLM lam).inverse‖ ≤ β ∧ ‖quadraticCLM lam‖ ≤ K := by
  apply SmoothMomentRepair.compact_inverse_quadratic_bounds lambdaRange isCompact_Icc
    linearCLM quadraticCLM (show Continuous linearCLM by
        let L : (Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] (Coeff →L[ℝ] Coeff) :=
          (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff) (F' := Coeff)).toLinearMap.comp
            Matrix.toLin'.toLinearMap
        exact L.continuous_of_finiteDimensional.comp (show Continuous linearMatrix by
            apply continuous_pi
            intro i
            apply continuous_pi
            intro j
            fin_cases i <;> fin_cases j <;> dsimp [linearMatrix, angularSlope, pressureSlope]
            · exact continuous_moment.comp (continuous_const.sub continuous_id)
            · exact (continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
                      (continuous_moment.comp (continuous_const.sub continuous_id))
            · exact continuous_const.mul
                      (continuous_moment.comp (continuous_const.sub (continuous_const.mul continuous_id)))
            · exact continuous_const.mul
                      ((continuous_exp.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))).mul
                        (continuous_moment.comp (continuous_const.sub (continuous_const.mul continuous_id)))))).continuousOn (show Continuous quadraticCLM by
        have hL : Continuous (quadraticCoefficientMap : Coeff → (Coeff →L[ℝ] Coeff →L[ℝ] Coeff)) := by
          apply (LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := Coeff)
            (F' := Coeff →L[ℝ] Coeff →L[ℝ] Coeff) quadraticCoefficientMap)
        have heq : quadraticCLM = fun lam => quadraticCoefficientMap (quadraticMoment lam ·) := rfl
        rw [heq]
        exact hL.comp (continuous_pi (fun j ↦ show Continuous (quadraticMoment · j) by
            apply continuousOn_univ.1
            apply continuousOn_integral_of_compact_support
              (k := Icc (2 * (j.val : ℝ) - 3 / 20) (2 * (j.val : ℝ) + 3 / 20)) isCompact_Icc
            · exact ((continuous_exp.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).mul
                      continuous_snd)).mul (((bump_contDiff j).continuous.comp continuous_snd).pow 2)).continuousOn
            · intro lam y _ hy
              have hz : bump j y = 0 := Classical.byContradiction (fun hn => hy (bump_support j hn))
              simp [hz]))).continuousOn
  intro lam hA
  exact ⟨linearEquivNonneg lam hA.1, linearEquivNonneg_coe lam hA.1⟩

section SmoothUniformInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def quadraticMap (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E) (c : E) : E :=
  B c + A c c

def tangent (B : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E) (c : E) : E →L[ℝ] E :=
  B.toContinuousLinearMap + A c + A.flip c

theorem quadratic_solution_distance B A
    β K r (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hA : ‖A‖ ≤ K)
    (hsmall : 4 * β * K * r ≤ 1) (c e d f : E)
    (hc : ‖c‖ ≤ r) (he : ‖e‖ ≤ r)
    (hceq : quadraticMap B A c = d) (heeq : quadraticMap B A e = f) :
    ‖c - e‖ ≤ 2 * β * ‖d - f‖ := by
  have hr : 0 ≤ r := (norm_nonneg c).trans hc
  have hB : ‖A c c - A e e‖ ≤ (2 * K * r) * ‖c - e‖ := by
    apply (SmoothMomentRepair.quadratic_sub_le A c e).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖A‖ * (‖c‖ + ‖e‖) ≤ K * (2 * r) :=
        mul_le_mul hA (by linarith) (by positivity) hK
      _ = _ := by ring
  have hid : B (c - e) = (d - f) - (A c c - A e e) := by
    rw [map_sub, ← hceq, ← heeq]
    unfold quadraticMap
    abel
  have hn : ‖c - e‖ ≤ β * ‖d - f‖ + (1 / 2 : ℝ) * ‖c - e‖ := by
    calc
      ‖c - e‖ = ‖B.symm (B (c - e))‖ := by rw [B.symm_apply_apply]
      _ ≤ β * ‖B (c - e)‖ := hinv _
      _ = β * ‖(d - f) - (A c c - A e e)‖ := by rw [hid]
      _ ≤ β * (‖d - f‖ + ‖A c c - A e e‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ
      _ ≤ β * (‖d - f‖ + (2 * K * r) * ‖c - e‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hB _) hβ
      _ ≤ β * ‖d - f‖ + (1 / 2 : ℝ) * ‖c - e‖ := by
        linarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (c - e))]
  linarith

/-- Contraction uniqueness patches the local smooth inverses throughout one
uniform debt ball. The resulting smoothness radius is quantitative. -/
theorem exists_smooth_solver_on_ball [FiniteDimensional ℝ E] [CompleteSpace E]
    B (A : E →L[ℝ] E →L[ℝ] E)
    β K r (hβ : 0 < β) (hK : 0 ≤ K) (hr : 0 < r)
    (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hA : ‖A‖ ≤ K)
    (hsmall : 4 * β * K * r ≤ 1) :
    ∃ g, ContDiffOn ℝ ∞ g (Metric.ball 0 (r / (4 * β))) ∧
      (∀ d ∈ Metric.ball 0 (r / (4 * β)), quadraticMap B A (g d) = d ∧ ‖g d‖ ≤ 2 * β * ‖d‖) ∧
      ∀ d ∈ Metric.ball 0 (r / (4 * β)), ∀ e ∈ Metric.ball 0 (r / (4 * β)),
        ‖g d - g e‖ ≤ 2 * β * ‖d - e‖ := by
  classical
  let ε : ℝ := r / (4 * β)
  have hε : 0 < ε := div_pos hr (by positivity)
  have hεeq : 2 * β * ε = r / 2 := by dsimp [ε]; field_simp ; ring
  choose f hf using (show ∀ d : Metric.ball (0 : E) ε, ∃! c,
      ‖c‖ ≤ r ∧ quadraticMap B A c = d by
      intro d
      apply MomentRepair.exists_unique_small_correction B (fun c => A c c) d β K r hβ.le hK hr.le hinv
      · intro c _
        exact (SmoothMomentRepair.quadratic_norm_le A c).trans
          (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
      · intro c _ e _
        exact (SmoothMomentRepair.quadratic_sub_le A c e).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA (add_nonneg (norm_nonneg _) (norm_nonneg _)))
            (norm_nonneg _))
      · exact hsmall
      · have hd : ‖(d : E)‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using d.property
        have hb := mul_lt_mul_of_pos_left hd (show 0 < 2 * β by positivity)
        linarith)
  let g : E → E := fun d => if hd : d ∈ Metric.ball (0 : E) ε then f ⟨d, hd⟩ else 0
  have hB : ∀ d (hd : d ∈ Metric.ball (0 : E) ε),
      (‖g d‖ ≤ r ∧ quadraticMap B A (g d) = d) ∧
      ∀ c, (‖c‖ ≤ r ∧ quadraticMap B A c = d) → c = g d := by
    intro d hd
    simpa only [g, dite_eq_left hd] using hf ⟨d, hd⟩
  have hE : ∀ d ∈ Metric.ball (0 : E) ε, ‖g d‖ ≤ 2 * β * ‖d‖ := by
    intro d hd
    have hz : quadraticMap B A 0 = 0 := by simp [quadraticMap]
    simpa only [sub_zero] using quadratic_solution_distance B A β K r hβ.le hK hinv hA hsmall
      (g d) 0 d 0 (hB d hd).1.1 (by simpa using hr.le) (hB d hd).1.2 hz
  have hF : ∀ d ∈ Metric.ball (0 : E) ε, ‖g d‖ < r := by
    intro d hd
    have hd' : ‖d‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hd
    have ht := mul_lt_mul_of_pos_left hd' (show 0 < 2 * β by positivity)
    linarith [hE d hd]
  refine ⟨g, ?_, fun d hd => ⟨(hB d hd).1.2, hE d hd⟩, ?_⟩
  · intro d hd
    obtain ⟨D, hD⟩ := (fun [FiniteDimensional ℝ E]
      B A
      (β K r : ℝ) (hβ : 0 ≤ β) (hK : 0 ≤ K)
      (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hA : ‖A‖ ≤ K)
      (hsmall : 4 * β * K * r ≤ 1) c (hc : ‖c‖ ≤ r) ↦ show (tangent B A c).IsInvertible by
        have hi : Injective (tangent B A c) := by
          intro x y hxy
          have hz : tangent B A c (x - y) = 0 := by rw [map_sub, hxy, sub_self]
          have hH := (fun B A
            (β K r : ℝ) (hβ : 0 ≤ β) (hK : 0 ≤ K)
            (hinv : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖) (hA : ‖A‖ ≤ K)
            (hsmall : 4 * β * K * r ≤ 1) c (hc : ‖c‖ ≤ r) x ↦ show ‖x‖ ≤ 2 * β * ‖tangent B A c x‖ by
              have hid : B x = tangent B A c x - (A c x + A x c) := by
                change B x = B x + A c x + A x c - (A c x + A x c)
                abel
              have hn : ‖x‖ ≤ β * ‖tangent B A c x‖ + (1 / 2 : ℝ) * ‖x‖ := by
                calc
                  ‖x‖ = ‖B.symm (B x)‖ := by rw [B.symm_apply_apply]
                  _ ≤ β * ‖B x‖ := hinv _
                  _ = β * ‖tangent B A c x - (A c x + A x c)‖ := by rw [hid]
                  _ ≤ β * (‖tangent B A c x‖ + ‖A c x + A x c‖) :=
                    mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ
                  _ ≤ β * (‖tangent B A c x‖ + (2 * K * r) * ‖x‖) :=
                    mul_le_mul_of_nonneg_left (add_le_add_right (show ‖A c x + A x c‖ ≤ (2 * K * r) * ‖x‖ by
                        calc
                          _ ≤ ‖A c x‖ + ‖A x c‖ := norm_add_le _ _
                          _ ≤ (K * r) * ‖x‖ + (K * ‖x‖) * r := by
                            apply add_le_add
                            · exact (A.le_opNorm₂ c x).trans
                                (mul_le_mul_of_nonneg_right (mul_le_mul hA hc (norm_nonneg c) hK) (norm_nonneg x))
                            · exact (A.le_opNorm₂ x c).trans
                                (mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg x)) hc
                                  (norm_nonneg c) (mul_nonneg hK (norm_nonneg x)))
                          _ = _ := by ring) _) hβ
                  _ ≤ β * ‖tangent B A c x‖ + (1 / 2 : ℝ) * ‖x‖ := by
                    linarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)]
              linarith) B A β K r hβ hK hinv hA hsmall c hc (x - y)
          rw [hz, norm_zero, mul_zero] at hH
          exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hH (norm_nonneg _)))
        let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (tangent B A c).toLinearMap
          ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
        exact ⟨e.toContinuousLinearEquiv, rfl⟩) B A β K r hβ.le hK hinv hA hsmall
      (g d) (hB d hd).1.1
    have hC : HasFDerivAt (quadraticMap B A) D.toContinuousLinearMap (g d) := by
      rw [hD]
      exact (fun c ↦ show HasFDerivAt (quadraticMap B A) (tangent B A c) c by
          convert! B.hasFDerivAt.add (A.hasFDerivAt.clm_apply (hasFDerivAt_id c)) using 1
          apply ContinuousLinearMap.ext
          intro x
          change B x + A c x + A x c = B x + (A c x + A x c)
          abel) (g d)
    have hq : ContDiffAt ℝ ∞ (quadraticMap B A) (g d) :=
      ((B.contDiff.add (A.contDiff.clm_apply contDiff_id) : ContDiff ℝ ∞ (quadraticMap B A))).contDiffAt
    let inv : E → E := hq.localInverse hC (by simp)
    have hqd : quadraticMap B A (g d) = d := (hB d hd).1.2
    have hG : ContDiffAt ℝ ∞ inv d := by
      simpa only [hqd] using hq.to_localInverse hC (by simp)
    have hJ : inv d = g d := by
      simpa only [hqd] using hq.localInverse_apply_image hC (by simp)
    have hL : ∀ᶠ x in 𝓝 d, ‖inv x‖ < r :=
      hG.continuousAt.norm.eventually
        (eventually_lt_nhds (by simpa only [hJ] using hF d hd))
    have hI : ∀ᶠ x in 𝓝 d, quadraticMap B A (inv x) = x := by
      have h := HasStrictFDerivAt.eventually_right_inverse (f' := D)
        (hq.hasStrictFDerivAt' hC (by simp))
      change ∀ᶠ x in 𝓝 (quadraticMap B A (g d)), quadraticMap B A (inv x) = x at h
      simpa only [hqd] using h
    have hM : g =ᶠ[𝓝 d] inv := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hd, hL, hI] with x hx hxr hxe
      exact ((hB x hx).2 (inv x) ⟨hxr.le, hxe⟩).symm
    exact (hG.congr_of_eventuallyEq hM).contDiffWithinAt
  · intro d hd e he
    exact quadratic_solution_distance B A β K r hβ.le hK hinv hA hsmall
      (g d) (g e) d e (hB d hd).1.1 (hB e he).1.1 (hB d hd).1.2 (hB e he).1.2

end SmoothUniformInverse

theorem actual_moment_map lam c :
    linearCLM lam c + quadraticCLM lam c c =
      ![∫ y, exp (angularSlope lam * y) * relative c y,
        ∫ y, exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)] := by
  rw [quadraticCLM_apply, relative_moment, pressure_change_moment]
  ext i
  fin_cases i <;> simp [linearCLM, linearMatrix, dotProduct, Fin.sum_univ_two]
  ring

/-- A single radius and a single bound work for the actual two-bump system for
every `lam ∈ [0,1/10]`. Smoothness and the derivative bound concern the debt
variable; no smoothness of an arbitrary choice in `lam` is asserted. -/
theorem uniform_reset_branch :
    ∃ ε L, 0 < ε ∧ 0 < L ∧ ∀ lam ∈ lambdaRange,
      ∃ c, ContDiffOn ℝ ∞ c (Ioo (-ε) ε) ∧ c 0 = 0 ∧
        ∀ δ ∈ Ioo (-ε) ε,
          (∫ y, exp (angularSlope lam * y) * relative (c δ) y) = δ ∧
          (∫ y, exp (pressureSlope lam * y) * ((1 + relative (c δ) y) ^ 2 - 1)) = 0 ∧
          ‖c δ‖ ≤ L * |δ| ∧ ‖deriv c δ‖ ≤ L ∧ ∀ y,
            |relative (c δ) y| ≤ L * |δ| ∧ |deriv (relative (c δ)) y| ≤ L * |δ| := by
  obtain ⟨β, K, hβ, hK, hE⟩ := uniform_operator_bounds
  obtain ⟨D, hD, hH⟩ := relative_first_jet_bound
  let r : ℝ := 1 / (4 * β * K)
  let ε : ℝ := r / (4 * β)
  let L : ℝ := (1 + D) * (2 * β)
  have hr : 0 < r := by dsimp [r]; positivity
  have hε : 0 < ε := div_pos hr (by positivity)
  have hL : 0 < L := mul_pos (by linarith) (by positivity)
  have hC : 2 * β ≤ L := by dsimp [L]; nlinarith
  have hLD : D * (2 * β) ≤ L := by dsimp [L]; linarith
  have hI : 4 * β * K * r ≤ 1 := by dsimp [r]; field_simp; rfl
  refine ⟨ε, L, hε, hL, ?_⟩
  intro lam hB
  let B := linearEquivNonneg lam hB.1
  have hJ : ‖B.symm.toContinuousLinearMap‖ ≤ β := by
    have h := (hE lam hB).1
    rw [← linearEquivNonneg_coe lam hB.1, ContinuousLinearMap.inverse_equiv] at h
    exact h
  have hO : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖ := fun x =>
    (B.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg x))
  obtain ⟨g, hg, hG, hN⟩ := exists_smooth_solver_on_ball B (quadraticCLM lam)
    β K r hβ hK.le hr hO (hE lam hB).2 hI
  let c : ℝ → Coeff := fun δ => g (debt δ)
  have hd : ∀ δ ∈ Ioo (-ε) ε, debt δ ∈ Metric.ball (0 : Coeff) ε := by
    intro δ hδ
    simpa [Metric.mem_ball, dist_zero_right] using (debt_norm_le δ).trans_lt (abs_lt.2 hδ)
  have hc : ContDiffOn ℝ ∞ c (Ioo (-ε) ε) :=
    hg.comp debt_contDiff.contDiffOn hd
  have hA : ∀ δ ∈ Ioo (-ε) ε, ‖c δ‖ ≤ (2 * β) * |δ| := by
    intro δ hδ
    exact ((hG (debt δ) (hd δ hδ)).2).trans
      (mul_le_mul_of_nonneg_left (debt_norm_le δ) (by positivity))
  have hF : c 0 = 0 := by
    have h := hA 0 (by constructor <;> linarith)
    simp [abs_zero, mul_zero, norm_le_zero_iff] at h
    exact h
  have hM : ∀ δ ∈ Ioo (-ε) ε, ∀ η ∈ Ioo (-ε) ε,
      ‖c δ - c η‖ ≤ (2 * β) * |δ - η| := by
    intro δ hδ η hη
    have hs : debt δ - debt η = debt (δ - η) := by
      ext i
      fin_cases i <;> simp [debt]
    apply (hN (debt δ) (hd δ hδ) (debt η) (hd η hη)).trans
    rw [hs]
    exact mul_le_mul_of_nonneg_left (debt_norm_le _) (by positivity)
  refine ⟨c, hc, hF, ?_⟩
  intro δ hδ
  have heq := (hG (debt δ) (hd δ hδ)).1
  change linearCLM lam (c δ) + quadraticCLM lam (c δ) (c δ) = debt δ at heq
  rw [actual_moment_map] at heq
  refine ⟨congrFun heq 0, congrFun heq 1,
    (hA δ hδ).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg δ)), ?_, ?_⟩
  · apply le_trans _ hC
    apply norm_deriv_le_of_lip' (show 0 ≤ 2 * β by positivity)
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with η hη
    simpa [norm_eq_abs] using hM η hη δ hδ
  · intro y
    have hb : D * ‖c δ‖ ≤ L * |δ| :=
      (mul_le_mul_of_nonneg_left (hA δ hδ) hD.le).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hLD (abs_nonneg δ))
    exact ⟨(hH (c δ) y).1.trans hb, (hH (c δ) y).2.trans hb⟩

section ActualHistory

open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail

/-- The factor `sqrt 2` cancels in every angular-history ratio. -/
def baseWeight (d : TailData) (y : ℝ) : ℝ :=
  exp (3 * y / 2) * radialAmplitude d.core.P d.core.dropLength d.core.lam y

def baseHistory (d : TailData) (y : ℝ) : ℝ :=
  (5 / 8) * d.core.P + primitive (baseWeight d) y

theorem baseWeight_contDiff d : ContDiff ℝ ∞ (baseWeight d) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul (radialAmplitude_contDiff _ _ _)

theorem baseWeight_pos d y : 0 < baseWeight d y :=
  mul_pos (exp_pos _) (mul_pos d.core.P_pos (exp_pos _))

theorem core_slope_lower (d : TailData) y :
    -d.core.lam ≤ slope d.core.dropLength d.core.lam y := by
  unfold OutgoingSchedule.slope
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num)
    (sub_nonneg.2 (sigma_le_one y))
  have h1 := mul_nonneg d.core.lam_pos.le
    (sub_nonneg.2 (sigma_le_one (y - (d.core.dropLength + 1))))
  linarith

theorem baseWeight_hasDerivAt d y :
    HasDerivAt (baseWeight d)
      (baseWeight d y * (1 + slope d.core.dropLength d.core.lam y)) y := by
  have he := (((hasDerivAt_id y).const_mul (3 : ℝ)).div_const 2).exp
  convert! he.mul (radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y) using 1
  dsimp [baseWeight]
  ring

theorem baseHistory_hasDerivAt d y :
    HasDerivAt (baseHistory d) (baseWeight d y) y :=
  (primitive_hasDerivAt (baseWeight_contDiff d).continuous y).const_add _

/-- The actual unflattened angular-history ratio is uniformly bounded;
the ideal incoming prefix is included explicitly. -/
theorem baseHistory_le d {y} (hy : 0 ≤ y) :
    baseHistory d y ≤ baseWeight d y / (1 - d.core.lam) := by
  have hk : 0 < 1 - d.core.lam := by linarith [d.core.lam_lt]
  let f : ℝ → ℝ := fun y => baseWeight d y / (1 - d.core.lam) - baseHistory d y
  have hf : ∀ y, HasDerivAt f
      (baseWeight d y * (1 + slope d.core.dropLength d.core.lam y) / (1 - d.core.lam) -
        baseWeight d y) y := fun y =>
    ((baseWeight_hasDerivAt d y).div_const _).sub (baseHistory_hasDerivAt d y)
  have hA : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt)
    intro y
    rw [(hf y).deriv]
    apply sub_nonneg.2
    apply (le_div_iff₀ hk).2
    exact mul_le_mul_of_nonneg_left (by linarith [core_slope_lower d y]) (baseWeight_pos d y).le
  have hB : 0 ≤ f 0 := by
    change 0 ≤ baseWeight d 0 / (1 - d.core.lam) - baseHistory d 0
    rw [(fun d ↦ show baseWeight d 0 = d.core.P by simp [baseWeight, radialAmplitude, logAmplitude, primitive])]
    simp only [baseHistory, primitive, intervalIntegral.integral_same, add_zero]
    apply sub_nonneg.2
    apply (le_div_iff₀ hk).2
    nlinarith [d.core.P_pos, d.core.lam_pos]
  have h := hA hy
  dsimp [f] at h hB
  linarith

def flattenShape (d : TailData) (y eta : ℝ) : ℝ :=
  exp ((sigma ((y - d.core.endpoint) / flattenLength) - 1) * logShape eta -
    sigma ((y - d.core.endpoint) / flattenLength) * log 2)

theorem shape_eq_exp eta : shape eta = exp (-logShape eta) := by
  rw [exp_neg, logShape, exp_log (by positivity)]
  rfl

theorem flattened_eq d y eta :
    flattened d (y, eta) =
      radialAmplitude d.core.P d.core.dropLength d.core.lam y * flattenShape d y eta := by
  unfold flattened angular flattenFactor flattenShape
  rw [shape_eq_exp, mul_assoc, ← exp_add]
  congr 2
  ring

def flatWeight (d : TailData) (eta y : ℝ) : ℝ :=
  exp (3 * y / 2) * flattened d (y, eta)

def flatHistory (d : TailData) (eta y : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta + primitive (flatWeight d eta) y

theorem flatWeight_contDiff d eta : ContDiff ℝ ∞ (flatWeight d eta) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul
    ((flattened_contDiff d).comp (contDiff_id.prodMk contDiff_const))

theorem flatWeight_pos d eta y : 0 < flatWeight d eta y :=
  mul_pos (exp_pos _) (flattened_pos d _)

theorem flatWeight_le_base d eta y : flatWeight d eta y ≤ baseWeight d y := by
  have hf : flatWeight d eta y = baseWeight d y * flattenShape d y eta := by
    unfold flatWeight baseWeight
    rw [flattened_eq]
    ring
  rw [hf]
  exact mul_le_of_le_one_right (baseWeight_pos d y).le ((show flattenShape d y eta ≤ 1 by
      apply exp_le_one_iff.2
      have hl : 0 ≤ logShape eta := log_nonneg (by linarith [sq_nonneg eta])
      have ha := mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (sigma_le_one ((y - d.core.endpoint) / flattenLength))) hl
      have hb := mul_nonneg (sigma_nonneg ((y - d.core.endpoint) / flattenLength))
        (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      linarith))

theorem compact_integral_contDiff (F : ℝ → ℝ → ℝ) a b (hab : a ≤ b)
    (hF : ContDiff ℝ ∞ (uncurry F)) :
    ContDiff ℝ ∞ (∫ t in a..b, F · t) := by
  apply contDiffOn_univ.1
  apply SmoothParameterIntegral.contDiffOn_intervalIntegral_of_continuous_jet isOpen_univ hab
  · intro t _
    exact (hF.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  · intro k
    rintro ⟨p, t⟩ _
    have hf : ContDiffAt ℝ ∞ (uncurry (fun t p => F p t)) (t, p) :=
      (hF.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
    have hj := ParametricFlatFactor.contDiffAt_partial_iteratedFDeriv (fun t p => F p t) k t p hf
    exact (hj.comp (p, t) (contDiffAt_snd.prodMk contDiffAt_fst)).continuousAt.continuousWithinAt

def etaRate (d : TailData) (eta y : ℝ) : ℝ :=
  (sigma ((y - d.core.endpoint) / flattenLength) - 1) * (2 * eta / (1 + eta ^ 2))

theorem logShape_hasDerivAt eta :
    HasDerivAt logShape (2 * eta / (1 + eta ^ 2)) eta := by
  convert! (((hasDerivAt_id eta).pow 2).const_add 1).log (by positivity : 1 + eta ^ 2 ≠ 0) using 1
  simp []

theorem logShape_deriv_bound (eta : ℝ) : |2 * eta / (1 + eta ^ 2)| ≤ 1 := by
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)), abs_of_pos (by positivity : 0 < 1 + eta ^ 2)]
  apply (div_le_one (by positivity : 0 < 1 + eta ^ 2)).2
  linarith [sq_nonneg (|eta| - 1), sq_abs eta]

theorem etaRate_bound d eta y : |etaRate d eta y| ≤ 1 := by
  unfold etaRate
  rw [abs_mul]
  have hs : |sigma ((y - d.core.endpoint) / flattenLength) - 1| ≤ 1 := by simp [abs_of_nonpos (sub_nonpos.2 (sigma_le_one _)), abs_of_nonpos, sub_nonpos, sigma_le_one, sigma_nonneg]
  exact (mul_le_mul hs (logShape_deriv_bound eta) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem flatWeight_eq d eta y :
    flatWeight d eta y = baseWeight d y * flattenShape d y eta := by
  unfold flatWeight baseWeight
  rw [flattened_eq]
  ring

theorem flatWeight_eta_bound d eta y :
    |flatWeight d eta y * etaRate d eta y| ≤ baseWeight d y := by
  rw [abs_mul, abs_of_pos (flatWeight_pos d eta y)]
  exact (mul_le_of_le_one_right (flatWeight_pos d eta y).le (etaRate_bound d eta y)).trans
    (flatWeight_le_base d eta y)

theorem etaRate_continuous d eta : Continuous (etaRate d eta) :=
  (sigma_contDiff.continuous.comp ((continuous_id.sub continuous_const).div_const _)
    |>.sub continuous_const).mul continuous_const

theorem shape_hasDerivAt eta :
    HasDerivAt shape (shape eta * (-(2 * eta / (1 + eta ^ 2)))) eta := by
  have h := (logShape_hasDerivAt eta).fun_neg.exp
  convert! h using 1
  · funext p
    exact shape_eq_exp p
  · rw [← shape_eq_exp]

theorem shape_le_one eta : shape eta ≤ 1 := by
  unfold shape
  apply inv_le_one_of_one_le₀
  linarith [sq_nonneg eta]

theorem flatHistory_hasDerivAt d eta y :
    HasDerivAt (flatHistory d · y)
      ((5 / 8) * d.core.P * (shape eta * (-(2 * eta / (1 + eta ^ 2)))) +
        ∫ t in (0 : ℝ)..y, flatWeight d eta t * etaRate d eta t) eta := by
  exact ((shape_hasDerivAt eta).const_mul ((5 / 8) * d.core.P)).fun_add (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := flatWeight d) (F' := fun eta t => flatWeight d eta t * etaRate d eta t)
      (bound := baseWeight d) (s := Metric.ball eta 1) (x₀ := eta) (a := 0) (b := y)
      (Metric.ball_mem_nhds eta (by norm_num))
      (Eventually.of_forall fun p => (flatWeight_contDiff d p).continuous.aestronglyMeasurable)
      ((flatWeight_contDiff d eta).continuous.intervalIntegrable 0 y)
      (((flatWeight_contDiff d eta).continuous.mul (etaRate_continuous d eta)).aestronglyMeasurable)
      (Eventually.of_forall fun t _ p _ => by
        simpa [norm_eq_abs] using flatWeight_eta_bound d p t)
      ((baseWeight_contDiff d).continuous.intervalIntegrable 0 y)
      (Eventually.of_forall fun t _ p _ => (fun (eta y : ℝ) ↦ show HasDerivAt (flatWeight d · y) (flatWeight d eta y * etaRate d eta y) eta by
          have h := (((logShape_hasDerivAt eta).const_mul
            (sigma ((y - d.core.endpoint) / flattenLength) - 1)).sub_const
              (sigma ((y - d.core.endpoint) / flattenLength) * log 2)).exp
          convert! h.const_mul (baseWeight d y) using 1
          · funext p
            exact flatWeight_eq d p y
          · rw [flatWeight_eq]
            dsimp [flattenShape, etaRate]
            ring) p t)).2

theorem flatHistory_deriv_bound d eta {y} (hy : 0 ≤ y) :
    |deriv (flatHistory d · y) eta| ≤ baseHistory d y := by
  rw [(flatHistory_hasDerivAt d eta y).deriv]
  have hC : |(5 / 8 : ℝ) * d.core.P * (shape eta * (-(2 * eta / (1 + eta ^ 2))))| ≤
      (5 / 8 : ℝ) * d.core.P := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) d.core.P_pos.le), abs_mul,
      abs_of_pos (shape_pos eta), abs_neg]
    have hA := mul_le_mul (shape_le_one eta) (logShape_deriv_bound eta) (abs_nonneg _) zero_le_one
    simpa using mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) d.core.P_pos.le)
  have hB : |∫ t in (0 : ℝ)..y, flatWeight d eta t * etaRate d eta t| ≤
      ∫ t in (0 : ℝ)..y, baseWeight d t := by
    apply (intervalIntegral.abs_integral_le_integral_abs hy).trans
    apply intervalIntegral.integral_mono hy
      ((((flatWeight_contDiff d eta).continuous.mul (etaRate_continuous d eta)).abs).intervalIntegrable 0 y)
      ((baseWeight_contDiff d).continuous.intervalIntegrable 0 y)
    exact flatWeight_eta_bound d eta
  exact (abs_add_le _ _).trans (add_le_add hC hB)

theorem flattenEnd_pos (d : TailData) : 0 < d.flattenEnd := by grind [d.core.holdStart_pos.trans_le, coreEndpoint_ge_hold, flattenEnd_gt_core]

def flatRatio (d : TailData) (eta : ℝ) : ℝ :=
  flatHistory d eta d.flattenEnd / (baseWeight d d.flattenEnd / 2)

theorem flatRatio_bounds d eta :
    0 ≤ flatRatio d eta ∧ flatRatio d eta ≤ 2 / (1 - d.core.lam) := by
  have hW : 0 < baseWeight d d.flattenEnd := baseWeight_pos d _
  have hI := (fun {y : ℝ} hy ↦ show 0 ≤ flatHistory d eta y ∧ flatHistory d eta y ≤ baseHistory d y by
      constructor
      · apply add_nonneg
        · grind [mul_nonneg, d.core.P_pos, shape_pos]
        · exact intervalIntegral.integral_nonneg hy (fun t _ => (flatWeight_pos d eta t).le)
      · apply add_le_add
        · have hs : shape eta ≤ 1 := by
            unfold shape
            apply inv_le_one_of_one_le₀
            linarith [sq_nonneg eta]
          exact mul_le_of_le_one_right (mul_nonneg (by norm_num) d.core.P_pos.le) hs
        · exact intervalIntegral.integral_mono hy ((flatWeight_contDiff d eta).continuous.intervalIntegrable 0 y)
            ((baseWeight_contDiff d).continuous.intervalIntegrable 0 y) (flatWeight_le_base d eta)) (flattenEnd_pos d).le
  have hB := baseHistory_le d (flattenEnd_pos d).le
  constructor
  · exact div_nonneg hI.1 (by positivity)
  · calc
      flatRatio d eta ≤ (baseWeight d d.flattenEnd / (1 - d.core.lam)) /
          (baseWeight d d.flattenEnd / 2) :=
        div_le_div_of_nonneg_right (hI.2.trans hB) (by positivity)
      _ = _ := by field_simp [hW.ne', show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]]

theorem flatRatio_deriv_bound d eta :
    |deriv (flatRatio d) eta| ≤ 2 / (1 - d.core.lam) := by
  have hW : 0 < baseWeight d d.flattenEnd := baseWeight_pos d _
  change |deriv (flatHistory d · d.flattenEnd / (baseWeight d d.flattenEnd / 2)) eta| ≤ _
  rw [deriv_div_const, abs_div, abs_of_pos (by positivity : 0 < baseWeight d d.flattenEnd / 2)]
  calc
    _ ≤ baseHistory d d.flattenEnd / (baseWeight d d.flattenEnd / 2) :=
      div_le_div_of_nonneg_right (flatHistory_deriv_bound d eta (flattenEnd_pos d).le) (by positivity)
    _ ≤ (baseWeight d d.flattenEnd / (1 - d.core.lam)) / (baseWeight d d.flattenEnd / 2) :=
      div_le_div_of_nonneg_right (baseHistory_le d (flattenEnd_pos d).le) (by positivity)
    _ = _ := by field_simp [hW.ne', show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]]

def decayFactor (d : TailData) : ℝ :=
  exp (-(1 - d.core.lam) * (d.uniformWait - 3))

/-- The actual normalized discrepancy at the first correction center. -/
def normalizedDebt (d : TailData) (eta : ℝ) : ℝ :=
  decayFactor d * (1 / (1 - d.core.lam) - flatRatio d eta)

theorem normalizedDebt_contDiff d : ContDiff ℝ ∞ (normalizedDebt d) := contDiff_const.mul (contDiff_const.sub ((show ContDiff ℝ ∞ (flatRatio d) by
      exact ((fun {y : ℝ} (hy : 0 ≤ y) ↦ show ContDiff ℝ ∞ (fun eta => flatHistory d eta y) by
          exact (contDiff_const.mul shape_contDiff).add
            (compact_integral_contDiff (flatWeight d) 0 y hy ((((contDiff_const.mul contDiff_snd).div_const 2).exp.mul
                ((flattened_contDiff d).comp (contDiff_snd.prodMk contDiff_fst)) : ContDiff ℝ ∞ (Function.uncurry (flatWeight d)))))) (flattenEnd_pos d).le).div_const _)))

theorem normalizedDebt_bounds d eta :
    |normalizedDebt d eta| ≤ 3 * decayFactor d ∧
      |deriv (normalizedDebt d) eta| ≤ 3 * decayFactor d := by
  have hk : 0 < 1 - d.core.lam := by linarith [d.core.lam_lt]
  have hA : 2 / (1 - d.core.lam) ≤ 3 := by
    apply (div_le_iff₀ hk).2
    linarith [d.core.lam_lt]
  have hR := flatRatio_bounds d eta
  have he : 0 ≤ decayFactor d := (exp_pos _).le
  constructor
  · unfold normalizedDebt
    rw [abs_mul, abs_of_nonneg he]
    have hC : |1 / (1 - d.core.lam) - flatRatio d eta| ≤ 3 := by
      apply abs_le.2
      have hD : 0 ≤ 1 / (1 - d.core.lam) := by positivity
      have hE : 2 / (1 - d.core.lam) = 2 * (1 / (1 - d.core.lam)) := by ring
      constructor <;> linarith
    nlinarith
  · have hd : deriv (normalizedDebt d) eta = -decayFactor d * deriv (flatRatio d) eta := by
            unfold normalizedDebt
            rw [deriv_const_mul_field, deriv_const_sub]
            ring
    rw [hd, abs_mul, abs_neg, abs_of_nonneg he]
    have hB := (flatRatio_deriv_bound d eta).trans hA
    nlinarith

theorem decayFactor_le d (hlam : d.core.lam ≤ 1 / 15) :
    decayFactor d ≤ exp 3 * d.core.lam ^ (28 : ℕ) := by
  have hA : log (1 / d.core.lam) = -log d.core.lam := by
    rw [one_div, log_inv]
  have he : decayFactor d = exp (3 * (1 - d.core.lam)) *
      d.core.lam ^ (30 * (1 - d.core.lam)) := by
    rw [decayFactor, TailData.uniformWait, hA, rpow_def_of_pos d.core.lam_pos, ← exp_add]
    congr 1
    ring
  rw [he]
  apply mul_le_mul
  · apply exp_le_exp.2
    linarith [d.core.lam_pos]
  · have hp : d.core.lam ^ (30 * (1 - d.core.lam)) ≤ d.core.lam ^ ((28 : ℕ) : ℝ) :=
      rpow_le_rpow_of_exponent_ge d.core.lam_pos (by linarith [d.core.lam_lt] : d.core.lam ≤ 1) (by norm_num; linarith)
    simpa [rpow_natCast] using hp
  · exact rpow_nonneg d.core.lam_pos.le _
  · exact (exp_pos _).le

/-- The normalized debt and its first angular derivative obey the requested
power bound for the actual waiting duration. The constant is universal. -/
theorem actual_debt_first_jet_bound d (hlam : d.core.lam ≤ 1 / 15) eta :
    |normalizedDebt d eta| ≤ (3 * exp 3) * d.core.lam ^ (28 : ℕ) ∧
    |deriv (normalizedDebt d) eta| ≤ (3 * exp 3) * d.core.lam ^ (28 : ℕ) := by
  have hb := normalizedDebt_bounds d eta
  have he := decayFactor_le d hlam
  constructor <;> linarith [hb.1, hb.2]

theorem finalAngular_before_release d eta {y}
    (hy : y ≤ d.releaseStart) : finalAngular d (y, eta) = flattened d (y, eta) := by
  have hA : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  simp [finalAngular, releaseAdjustment_early d (by linarith : y - d.releaseStart ≤ 0), tailShape_early d (by linarith [tailStart_gt_release d] : y - tailStart d ≤ 1), hA]

/-- The angular history of the actual unedited full outgoing profile, divided
by its common harmless factor `sqrt 2`. -/
def fullHistory (d : TailData) (eta y : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta +
    ∫ t in (0 : ℝ)..y, exp (3 * t / 2) * finalAngular d (t, eta)

theorem first_center_after_flatten (d : TailData) : d.flattenEnd ≤ d.releaseStart - 3 := by grind [TailData.releaseStart, uniformWait_gt_twentyseven]

/-- A reset for the actual scheduled debt, including the uniform first angular
jet estimate needed for later profile estimates. -/
structure ResetWitness (d : TailData) (K : ℝ) where
  coefficients : ℝ → Coeff
  smooth : ContDiff ℝ ∞ coefficients
  angular : ∀ eta,
    (∫ u, exp (angularSlope d.core.lam * u) * relative (coefficients eta) u) = normalizedDebt d eta
  pressure : ∀ eta,
    (∫ u, exp (pressureSlope d.core.lam * u) * ((1 + relative (coefficients eta) u) ^ 2 - 1)) = 0
  coefficient_bound : ∀ eta, ‖coefficients eta‖ ≤ K * d.core.lam ^ (28 : ℕ)
  eta_derivative_bound : ∀ eta, ‖deriv coefficients eta‖ ≤ K * d.core.lam ^ (28 : ℕ)
  small_jets : ∀ eta u,
    |relative (coefficients eta) u| ≤ 1 / 2 ∧
      |deriv (relative (coefficients eta)) u| ≤ d.core.lam / 4

/-- The complete outgoing data themselves supply a sufficiently small debt.
No small-debt assumption or parameter-derivative assumption remains. -/
theorem exists_scheduled_reset :
    ∃ lam0 K, 0 < lam0 ∧ 0 < K ∧ ∀ d, d.core.lam < lam0 →
      Nonempty (ResetWitness d K) := by
  obtain ⟨ε, L, hε, hL, hF⟩ := uniform_reset_branch
  let C : ℝ := 3 * exp 3
  have hC : 0 < C := by dsimp [C]; positivity
  let lam0 : ℝ := min (1 / 15) (min (ε / C) (1 / (4 * L * C)))
  have hG : 0 < lam0 := lt_min (by norm_num) (lt_min (div_pos hε hC) (by positivity))
  refine ⟨lam0, L * C, hG, mul_pos hL hC, ?_⟩
  intro d hd
  have hA : d.core.lam ≤ 1 / 15 := (lt_of_lt_of_le hd (min_le_left _ _)).le
  have hδsmall : L * (C * d.core.lam ^ (28 : ℕ)) ≤ d.core.lam / 4 := by
    have hE := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))
    have hH := (lt_div_iff₀ (show 0 < 4 * L * C by positivity)).1 hE
    have hp := mul_le_mul_of_nonneg_left ((fun d ↦ show d.core.lam ^ (28 : ℕ) ≤ d.core.lam ^ (2 : ℕ) by
        have h : d.core.lam ^ ((28 : ℕ) : ℝ) ≤ d.core.lam ^ ((2 : ℕ) : ℝ) :=
          rpow_le_rpow_of_exponent_ge d.core.lam_pos (by linarith [d.core.lam_lt]) (by norm_num)
        simpa [rpow_natCast] using h) d) (show 0 ≤ L * C by positivity)
    linarith [mul_lt_mul_of_pos_right hH d.core.lam_pos]
  have hδ : ∀ eta, normalizedDebt d eta ∈ Ioo (-ε) ε := by
    intro eta
    exact abs_lt.1 ((actual_debt_first_jet_bound d hA eta).1.trans_lt (show C * d.core.lam ^ (28 : ℕ) < ε by
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((fun d ↦ show d.core.lam ^ (28 : ℕ) ≤ d.core.lam by
            have h : d.core.lam ^ ((28 : ℕ) : ℝ) ≤ d.core.lam ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_ge d.core.lam_pos (by linarith [d.core.lam_lt]) (by norm_num)
            simpa [rpow_natCast, rpow_one] using h) d) hC.le)
        have hE := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))
        linarith [(lt_div_iff₀ hC).1 hE]))
  obtain ⟨c, hc, _, hB⟩ := hF d.core.lam ⟨d.core.lam_pos.le, d.core.lam_lt.le⟩
  let a : ℝ → Coeff := fun eta => c (normalizedDebt d eta)
  have ha : ContDiff ℝ ∞ a := by
    apply contDiffOn_univ.1
    exact hc.comp (normalizedDebt_contDiff d).contDiffOn (fun eta _ => hδ eta)
  refine ⟨{
    coefficients := a
    smooth := ha
    angular := fun eta => (hB _ (hδ eta)).1
    pressure := fun eta => (hB _ (hδ eta)).2.1
    coefficient_bound := ?_
    eta_derivative_bound := ?_
    small_jets := ?_ }⟩
  · intro eta
    have hb := (hB _ (hδ eta)).2.2.1
    have hd : |normalizedDebt d eta| ≤ C * d.core.lam ^ (28 : ℕ) :=
      (actual_debt_first_jet_bound d hA eta).1
    apply hb.trans
    calc
      _ ≤ L * (C * d.core.lam ^ (28 : ℕ)) := mul_le_mul_of_nonneg_left hd hL.le
      _ = _ := by ring
  · intro eta
    have hcD : HasDerivAt c (deriv c (normalizedDebt d eta)) (normalizedDebt d eta) :=
      ((hc.contDiffAt (isOpen_Ioo.mem_nhds (hδ eta))).differentiableAt (by simp)).hasDerivAt
    have hdD := ((normalizedDebt_contDiff d).differentiable (by simp) eta).hasDerivAt
    have hD := hcD.scomp eta hdD
    change HasDerivAt a _ eta at hD
    rw [hD.deriv, norm_smul, norm_eq_abs]
    have hb := (hB _ (hδ eta)).2.2.2.1
    have hd := (actual_debt_first_jet_bound d hA eta).2
    calc
      _ ≤ (C * d.core.lam ^ (28 : ℕ)) * L :=
        mul_le_mul hd hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · intro eta u
    have hv := (hB _ (hδ eta)).2.2.2.2 u
    have hb := mul_le_mul_of_nonneg_left (actual_debt_first_jet_bound d hA eta).1 hL.le
    constructor
    · grind
    · exact hv.2.trans (hb.trans hδsmall)

def correctionCenter (d : TailData) : ℝ := d.releaseStart - 3

def referenceAmplitude (d : TailData) : ℝ :=
  (radialAmplitude d.core.P d.core.dropLength d.core.lam d.flattenEnd / 2) *
    exp ((1 / 2 + d.core.lam) * d.flattenEnd)

theorem reference_matches d {y} (hy : d.flattenEnd ≤ y) :
    baseE d.core.lam (referenceAmplitude d) y =
      radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  have h := radialAmplitude_hold (P := d.core.P) (lam := d.core.lam)
    d.core.dropLength_pos.le ((coreEndpoint_ge_hold d).trans (flattenEnd_gt_core d).le : d.core.holdStart ≤ d.flattenEnd) hy
  rw [h]
  unfold baseE referenceAmplitude
  rw [mul_assoc, ← exp_add]
  rw [(by ring : (1 / 2 + d.core.lam) * d.flattenEnd + (-1 / 2 - d.core.lam) * y = -(1 / 2 + d.core.lam) * (y - d.flattenEnd))]
  ring

theorem last_four_after_flatten (d : TailData) : d.flattenEnd < d.releaseStart - 4 := by grind [TailData.releaseStart, uniformWait_gt_twentyseven]

theorem original_matches_reference d eta {y}
    (hy : y ∈ Icc (d.releaseStart - 4) d.releaseStart) :
    finalAngular d (y, eta) = baseE d.core.lam (referenceAmplitude d) y := by
  have hf : d.flattenEnd ≤ y := (last_four_after_flatten d).le.trans hy.1
  rw [finalAngular_uniform_wait d eta hf hy.2, reference_matches d hf]

theorem weighted_baseE lam e0 y :
    exp (3 * y / 2) * baseE lam e0 y = e0 * exp ((1 - lam) * y) := by
  unfold baseE
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

theorem relative_zero_outside d c {y}
    (hy : y ∉ Ioo (d.releaseStart - 4) d.releaseStart) :
    relative c (y - correctionCenter d) = 0 := by
  apply Classical.byContradiction
  intro hn
  have hs := relative_support c hn
  apply hy
  dsimp [correctionCenter] at hs
  constructor <;> linarith [hs.1, hs.2]

/-- The actual complete outgoing angular field after the two relative bumps. -/
def correctedAngular (d : TailData) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  finalAngular d p * (1 + relative (c p.2) (p.1 - correctionCenter d))

theorem correctedAngular_contDiff d c (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (correctedAngular d c) :=
  (finalAngular_contDiff d).mul
    (contDiff_const.add (relative_joint_contDiff.comp
      ((hc.comp contDiff_snd).prodMk (contDiff_fst.sub contDiff_const))))

theorem correctedAngular_unchanged d c eta {y}
    (hy : y ∉ Ioo (d.releaseStart - 4) d.releaseStart) :
    correctedAngular d c (y, eta) = finalAngular d (y, eta) := by
  simp [correctedAngular, relative_zero_outside d (c eta) hy]

theorem corrected_matches_reference d c eta {y}
    (hy : y ∈ Ioo (d.releaseStart - 4) d.releaseStart) :
    correctedAngular d c (y, eta) =
      modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (c eta) y := by
  unfold correctedAngular modifiedE
  rw [original_matches_reference d eta ⟨hy.1.le, hy.2.le⟩]

theorem corrected_pressure_reference d c eta y :
    (correctedAngular d c (y, eta)) ^ 2 - (finalAngular d (y, eta)) ^ 2 =
      (modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (c eta) y) ^ 2 -
        (baseE d.core.lam (referenceAmplitude d) y) ^ 2 := by
  by_cases hy : y ∈ Ioo (d.releaseStart - 4) d.releaseStart
  · rw [corrected_matches_reference d c eta hy, original_matches_reference d eta ⟨hy.1.le, hy.2.le⟩]
  · rw [correctedAngular_unchanged d c eta hy]
    simp [modifiedE, relative_zero_outside d (c eta) hy]

namespace ResetWitness
open scoped BigOperators ContDiff Topology

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem positive p : 0 < correctedAngular d w.coefficients p := by
  apply mul_pos (finalAngular_pos d p)
  have h := (abs_le.1 (w.small_jets p.2 (p.1 - correctionCenter d)).1).1
  linarith

theorem pressure_neutral eta :
    (∫ y, (correctedAngular d w.coefficients (y, eta)) ^ 2 - (finalAngular d (y, eta)) ^ 2) = 0 := by simp [corrected_pressure_reference, pressure_integral_formula, w.pressure eta, mul_zero]

theorem angular_change eta :
    (∫ y, exp (3 * y / 2) *
      (correctedAngular d w.coefficients (y, eta) - finalAngular d (y, eta))) =
      (baseWeight d (correctionCenter d) / 2) * normalizedDebt d eta := by
  simp_rw [(fun d c (eta y : ℝ) ↦ show correctedAngular d c (y, eta) - finalAngular d (y, eta) =
        modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (c eta) y -
          baseE d.core.lam (referenceAmplitude d) y by
      by_cases hy : y ∈ Ioo (d.releaseStart - 4) d.releaseStart
      · rw [corrected_matches_reference d c eta hy, original_matches_reference d eta ⟨hy.1.le, hy.2.le⟩]
      · rw [correctedAngular_unchanged d c eta hy]
        simp [modifiedE, relative_zero_outside d (c eta) hy])]
  have hm : (∫ y, exp ((1 - d.core.lam) * y) * relative (w.coefficients eta) y) =
      normalizedDebt d eta := w.angular eta
  rw [(show (fun y => exp (3 * y / 2) *
      (modifiedE d.core.lam (referenceAmplitude d) (correctionCenter d) (w.coefficients eta) y -
        baseE d.core.lam (referenceAmplitude d) y)) =
      (fun y => referenceAmplitude d * (exp ((1 - d.core.lam) * y) *
        relative (w.coefficients eta) (y - correctionCenter d))) by
      funext y
      calc
        _ = (exp (3 * y / 2) * baseE d.core.lam (referenceAmplitude d) y) *
            relative (w.coefficients eta) (y - correctionCenter d) := by unfold modifiedE; ring
        _ = _ := by rw [weighted_baseE]; ring), integral_const_mul, weighted_translate_integral, hm, ← mul_assoc, (fun d ↦ show referenceAmplitude d * exp ((1 - d.core.lam) * correctionCenter d) =
        baseWeight d (correctionCenter d) / 2 by
      rw [← weighted_baseE, reference_matches d (y := correctionCenter d)
        (first_center_after_flatten d)]
      unfold baseWeight
      ring)]

end ResetWitness

def correctedHistory (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta +
    ∫ t in (0 : ℝ)..d.releaseStart, exp (3 * t / 2) * correctedAngular d c (t, eta)

namespace ResetWitness
open scoped BigOperators ContDiff Topology

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem exact_endpoint eta : correctedHistory d w.coefficients eta =
    baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) := by
  have hm : IntervalIntegrable (fun y => exp (3 * y / 2) *
      correctedAngular d w.coefficients (y, eta)) volume 0 d.releaseStart :=
    (((continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))).mul
      ((correctedAngular_contDiff d w.coefficients w.smooth).continuous.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have ho : IntervalIntegrable (fun y => exp (3 * y / 2) * finalAngular d (y, eta))
      volume 0 d.releaseStart :=
    (((continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))).mul
      ((finalAngular_contDiff d).continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hA :
      (∫ y in (0 : ℝ)..d.releaseStart, exp (3 * y / 2) * correctedAngular d w.coefficients (y, eta)) -
      (∫ y in (0 : ℝ)..d.releaseStart, exp (3 * y / 2) * finalAngular d (y, eta)) =
        (baseWeight d (correctionCenter d) / 2) * normalizedDebt d eta := by
    rw [← intervalIntegral.integral_sub hm ho]
    have hf : (fun y => exp (3 * y / 2) * correctedAngular d w.coefficients (y, eta) -
        exp (3 * y / 2) * finalAngular d (y, eta)) =
        (fun y => exp (3 * y / 2) *
          (correctedAngular d w.coefficients (y, eta) - finalAngular d (y, eta))) := by funext y; ring
    rw [hf, (fun d (f : ℝ → ℝ)
      (hf : ∀ y, y ∉ Ioo (d.releaseStart - 4) d.releaseStart → f y = 0) ↦ show (∫ y in (0 : ℝ)..d.releaseStart, f y) = ∫ y, f y by
        have hR : 0 ≤ d.releaseStart := (flattenEnd_pos d).le.trans (releaseStart_gt_flattenEnd d).le
        rw [intervalIntegral.integral_of_le hR]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        apply hf y
        intro hw
        apply hy
        exact ⟨(flattenEnd_pos d).trans ((last_four_after_flatten d).trans hw.1), hw.2.le⟩) d _ (fun y hy => by
      rw [correctedAngular_unchanged d w.coefficients eta hy, sub_self, mul_zero])]
    exact w.angular_change eta
  rw [(show (baseWeight d (correctionCenter d) / 2) * normalizedDebt d eta =
      baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) - fullHistory d eta d.releaseStart by
      rw [(fun d eta ↦ show normalizedDebt d eta =
          (baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) - fullHistory d eta d.releaseStart) /
            (baseWeight d (d.releaseStart - 3) / 2) by
          have hR : 0 ≤ d.releaseStart := (flattenEnd_pos d).le.trans (releaseStart_gt_flattenEnd d).le
          rw [(fun {y : ℝ}
           hy0 (hyR : y ≤ d.releaseStart) ↦ show fullHistory d eta y = flatHistory d eta y by
              unfold fullHistory flatHistory primitive
              congr 1
              apply intervalIntegral.integral_congr
              intro t ht
              have ht' : t ≤ y := (uIcc_of_le hy0 ▸ ht).2
              change exp (3 * t / 2) * finalAngular d (t, eta) = flatWeight d eta t
              rw [finalAngular_before_release d eta (ht'.trans hyR)]
              rfl) hR le_rfl]
          rw [(show baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) -
              flatHistory d eta d.releaseStart =
              baseWeight d d.flattenEnd / (2 * (1 - d.core.lam)) - flatHistory d eta d.flattenEnd by
              rw [((fun {y : ℝ} hy ↦ show flatHistory d eta y = flatHistory d eta d.flattenEnd +
                  (baseWeight d y - baseWeight d d.flattenEnd) / (2 * (1 - d.core.lam)) by
                     have hk : 1 - d.core.lam ≠ 0 := by linarith [d.core.lam_lt]
                     have hB := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                       ((flatWeight_contDiff d eta).continuous.intervalIntegrable 0 d.flattenEnd)
                       ((flatWeight_contDiff d eta).continuous.intervalIntegrable d.flattenEnd y)
                     unfold flatHistory primitive
                     rw [← hB, (intervalIntegral.integral_eq_sub_of_hasDerivAt (show ∀ t ∈ uIcc d.flattenEnd y,
                           HasDerivAt (baseWeight d · / (2 * (1 - d.core.lam))) (flatWeight d eta t) t by
                           intro t ht
                           have htF : d.flattenEnd ≤ t := (uIcc_of_le hy ▸ ht).1
                           have htH : d.core.holdStart ≤ t :=
                             (coreEndpoint_ge_hold d).trans ((flattenEnd_gt_core d).le.trans htF)
                           rw [(fun {y : ℝ} hy ↦ show flatWeight d eta y = baseWeight d y / 2 by
                               unfold flatWeight baseWeight
                               rw [flattened_uniform d eta hy]
                               ring) htF]
                           convert! (baseWeight_hasDerivAt d t).div_const (2 * (1 - d.core.lam)) using 1
                           rw [slope_hold d.core.dropLength_pos.le htH]
                           field_simp ; ring)
                         ((flatWeight_contDiff d eta).continuous.intervalIntegrable d.flattenEnd y))]
                     ring) (releaseStart_gt_flattenEnd d).le)]
              ring), (show baseWeight d (d.releaseStart - 3) =
              baseWeight d d.flattenEnd * exp ((1 - d.core.lam) * (d.uniformWait - 3)) by
              rw [(fun d {a y : ℝ}
                (ha : d.core.holdStart ≤ a) (hay : a ≤ y) ↦ show baseWeight d y = baseWeight d a * exp ((1 - d.core.lam) * (y - a)) by
                  have h := radialAmplitude_hold (P := d.core.P) (lam := d.core.lam)
                    d.core.dropLength_pos.le ha hay
                  unfold baseWeight
                  rw [h]
                  calc
                    _ = radialAmplitude d.core.P d.core.dropLength d.core.lam a *
                        (exp (3 * y / 2) * exp (-(1 / 2 + d.core.lam) * (y - a))) := by ring
                    _ = radialAmplitude d.core.P d.core.dropLength d.core.lam a *
                        (exp (3 * a / 2) * exp ((1 - d.core.lam) * (y - a))) := by
                      rw [← exp_add, ← exp_add]
                      congr 2
                      ring
                    _ = _ := by ring) d ((coreEndpoint_ge_hold d).trans (flattenEnd_gt_core d).le)
                (first_center_after_flatten d)]
              congr 2
              dsimp [TailData.releaseStart]
              ring)]
          unfold normalizedDebt flatRatio decayFactor
          rw [show -(1 - d.core.lam) * (d.uniformWait - 3) = -((1 - d.core.lam) * (d.uniformWait - 3)) by ring,
            exp_neg]
          field_simp [(baseWeight_pos d d.flattenEnd).ne', exp_ne_zero,
            show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]])]
      change (baseWeight d (correctionCenter d) / 2) *
        ((baseWeight d d.releaseStart / (2 * (1 - d.core.lam)) - fullHistory d eta d.releaseStart) /
          (baseWeight d (correctionCenter d) / 2)) = _
      field_simp [(baseWeight_pos d (correctionCenter d)).ne'])] at hA
  unfold correctedHistory fullHistory at *
  linarith

end ResetWitness

theorem full_weight_ideal d eta {y} (hy : y ≤ 0) :
    exp (3 * y / 2) * finalAngular d (y, eta) =
      (d.core.P * shape eta) * exp ((8 / 5 : ℝ) * y) := by
  rw [finalAngular_before d eta
    (hy.trans (d.core.holdStart_pos.le.trans (coreEndpoint_ge_hold d))),
    angular_ideal d.core.dropLength_pos.le hy]
  calc
    _ = (d.core.P * shape eta) * (exp (3 * y / 2) * exp (y / 10)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

/-- The ideal incoming segment fixes the prefix as an actual improper integral. -/
theorem history_from_ideal_prefix (d : TailData) eta f
    (hf : Continuous f)
    (hprefix : ∀ y ≤ 0, f y = (d.core.P * shape eta) * exp ((8 / 5 : ℝ) * y))
    {y} (hy : 0 ≤ y) :
    IntegrableOn f (Iic y) ∧
      (∫ t in Iic y, f t) = (5 / 8) * d.core.P * shape eta + ∫ t in (0 : ℝ)..y, f t := by
  have hB : IntegrableOn (fun t => (d.core.P * shape eta) * exp ((8 / 5 : ℝ) * t))
      (Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 8 / 5) 0).const_mul (d.core.P * shape eta)
  have h0 : IntegrableOn f (Iic (0 : ℝ)) :=
    IntegrableOn.congr_fun hB (fun t ht => (hprefix t ht).symm) measurableSet_Iic
  have hi : IntegrableOn f (Iic y) := by
    rw [← Iic_union_Ioc_eq_Iic hy]
    exact h0.union hf.integrableOn_Ioc
  have he : (∫ t in Iic (0 : ℝ), f t) = (5 / 8) * d.core.P * shape eta := by
    calc
      _ = ∫ t in Iic (0 : ℝ), (d.core.P * shape eta) * exp ((8 / 5 : ℝ) * t) :=
        setIntegral_congr_fun measurableSet_Iic (fun t ht => hprefix t ht)
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 8 / 5) 0]
        norm_num
        ring
  refine ⟨hi, ?_⟩
  have hA := intervalIntegral.integral_Iic_sub_Iic h0 hi
  rw [he] at hA
  linarith

namespace ResetWitness
open scoped BigOperators ContDiff Topology

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

end ResetWitness

end ActualHistory

end NavierStokes.UniformAngularReset
