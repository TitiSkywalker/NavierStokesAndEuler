module

public import NavierStokes.WeightedQuotients
public import NavierStokes.ParametricFlatFactor
public import Aesop.BuiltinRules
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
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
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
open Nat

@[expose] public section

/-!
# Genuine derivative bounds for polynomially weighted Gaussian edges

The scalar derivative polynomials are the actual ones from `FlatCutoff`.
Compactness bounds the derivatives of the smooth coefficient; the full
Fréchet product rule then gives estimates for all joint derivative tensors.
-/

noncomputable section

open Set Function Filter Polynomial
open scoped BigOperators ContDiff Topology

namespace NavierStokes.EdgeWeightJets
open scoped BigOperators ContDiff Topology

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

noncomputable def coefficientMass (p : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

theorem coefficientMass_nonneg p : 0 ≤ coefficientMass p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem polynomial_eval_bound p {x T} (hT : 1 ≤ T) (hx : |x| ≤ T) :
    |p.eval x| ≤ coefficientMass p * T ^ p.natDegree := by
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * T ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (pow_le_pow_left₀ (abs_nonneg x) hx i).trans
        (pow_le_pow_right₀ hT (le_of_lt_succ (Finset.mem_range.1 hi)))
    _ = _ := by rw [← Finset.sum_mul]; rfl

noncomputable def jetMass (c : ℝ) (p : ℝ[X]) (n : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (n + 1), coefficientMass (FlatCutoff.jetPolynomial c p i)

noncomputable def jetOrder (c : ℝ) (p : ℝ[X]) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (FlatCutoff.jetPolynomial c p i).natDegree

theorem jetMass_pos c p n : 0 < jetMass c p n := by grind [jetMass, Finset.sum_nonneg, coefficientMass_nonneg]

theorem polynomialEdge_jets_bound {c} (hc : 0 < c) p n
    {d} (hd : 0 < d) :
    ∃ C, 0 < C ∧ ∃ N, ∀ i ≤ n, ∀ x, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (FlatCutoff.polynomialEdge c p) x‖ ≤
        C * FlatCutoff.edge c x / x ^ N := by
  let M := jetMass c p n
  let N := jetOrder c p n
  refine ⟨M * (d + 1) ^ N, mul_pos (jetMass_pos c p n) (pow_pos (by linarith) _), N, ?_⟩
  intro i hi x hx hxd
  let T := max 1 x⁻¹
  have hT : 1 ≤ T := le_max_left _ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    FlatCutoff.iteratedDeriv_polynomialEdge hc p i]
  simp [FlatCutoff.polynomialEdge, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (FlatCutoff.edge_nonneg c x)]
  calc
    _ ≤ (M * T ^ N) * FlatCutoff.edge c x :=
      mul_le_mul_of_nonneg_right (show |(FlatCutoff.jetPolynomial c p i).eval x⁻¹| ≤ M * T ^ N by
          exact (polynomial_eval_bound _ hT (show |x⁻¹| ≤ T by rw [abs_of_pos (inv_pos.2 hx)]; exact le_max_right _ _)).trans
            (mul_le_mul ((fun c p {i n : ℕ} (hi : i ≤ n) ↦ show coefficientMass (FlatCutoff.jetPolynomial c p i) ≤ jetMass c p n by
                have h := Finset.single_le_sum
                  (fun j _ => coefficientMass_nonneg (FlatCutoff.jetPolynomial c p j))
                  (Finset.mem_range.2 (lt_succ_of_le hi))
                dsimp [jetMass]
                linarith) c p hi)
              (pow_le_pow_right₀ hT ((fun c p {i n : ℕ} (hi : i ≤ n) ↦ show (FlatCutoff.jetPolynomial c p i).natDegree ≤ jetOrder c p n by
                  exact Finset.single_le_sum (f := fun k => (FlatCutoff.jetPolynomial c p k).natDegree)
                    (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.2 (lt_succ_of_le hi))) c p hi))
              (pow_nonneg (zero_le_one.trans hT) _) (jetMass_pos c p n).le)) (FlatCutoff.edge_nonneg c x)
    _ ≤ (M * ((d + 1) / x) ^ N) * FlatCutoff.edge c x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hT) (show T ≤ (d + 1) / x by
            apply max_le <;> apply (le_div_iff₀ hx).2
            · linarith
            · rw [inv_mul_cancel₀ hx.ne']
              linarith) N)
          (jetMass_pos c p n).le) (FlatCutoff.edge_nonneg c x)
    _ = _ := by rw [div_pow]; ring

theorem edge_div_pow_eq_polynomial c j :
    (fun x => FlatCutoff.edge c x / x ^ j) =
      FlatCutoff.polynomialEdge c (X ^ j) := by
  rw [← FlatCutoff.polynomialEdge_one c, FlatCutoff.polynomialEdge_div_pow]
  simp [one_mul]

theorem edge_div_pow_jets_bound {c} (hc : 0 < c) j n {d} (hd : 0 < d) :
    ∃ C, 0 < C ∧ ∃ N, ∀ i ≤ n, ∀ x, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (fun x => FlatCutoff.edge c x / x ^ j) x‖ ≤
        C * FlatCutoff.edge c x / x ^ N := by simp_all [edge_div_pow_eq_polynomial, polynomialEdge_jets_bound]

section Joint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDeriv_snd_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    n (y : E × ℝ) :
    ‖iteratedFDeriv ℝ n (fun y => f y.2) y‖ ≤ ‖iteratedFDeriv ℝ n f y.2‖ := by
  let L : E × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  change ‖iteratedFDeriv ℝ n (f ∘ L) y‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf y (nat_le_infty n)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_snd_le _ _ _) : (∏ _i, ‖L‖) ≤ 1) (norm_nonneg (iteratedFDeriv ℝ n f (L y)))).trans_eq (mul_one _)

noncomputable def weighted (c : ℝ) (j : ℕ) (B : E × ℝ → ℝ) (y : E × ℝ) : ℝ :=
  (FlatCutoff.edge c y.2 / y.2 ^ j) * B y

theorem weighted_contDiff {c} (hc : 0 < c) j {B : E × ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (weighted c j B) :=
  ((FlatCutoff.edge_div_pow_contDiff hc j).comp contDiff_snd).mul hB

/-- A bound for every actual joint derivative tensor through a fixed order.
Only smoothness of the coefficient and compactness of the parameter set are
assumed; no weighted derivative estimates are inputs. -/
theorem edge_mul_iteratedFDeriv_bound {c} (hc : 0 < c) j
    {B} (hB : ContDiff ℝ ∞ B) {S : Set E} (hS : IsCompact S)
    n {d} (hd : 0 < d) :
    ∃ C, 0 < C ∧ ∃ N, ∀ i ≤ n, ∀ p ∈ S, ∀ x, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (weighted c j B) (p, x)‖ ≤
        C * FlatCutoff.edge c x / x ^ N := by
  obtain ⟨A, hA, N, hF⟩ := edge_div_pow_jets_bound hc j n hd
  obtain ⟨D, hD, hI⟩ : ∃ C, 0 < C ∧ ∀ i ≤ n, ∀ p ∈ S, ∀ x ∈ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B (p, x)‖ ≤ C := by
    choose C hC hH using (show ∀ i, ∃ C, 0 ≤ C ∧ ∀ y ∈ S ×ˢ Icc (0 : ℝ) d,
        ‖iteratedFDeriv ℝ i B y‖ ≤ C by
        intro i
        obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
          (hB.continuous_iteratedFDeriv (nat_le_infty i)).continuousOn
        exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩)
    refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, ?_, ?_⟩
    · grind [Finset.sum_nonneg]
    · intro i hi p hp x hx
      have hs := Finset.single_le_sum (fun i _ => hC i)
        (Finset.mem_range.2 (lt_succ_of_le hi))
      exact (hH i (p, x) ⟨hp, hx⟩).trans (by linarith)
  refine ⟨(2 : ℝ) ^ n * A * D, by positivity, N, ?_⟩
  intro i hi p hp x hx hxd
  have he := FlatCutoff.edge_nonneg c x
  have hw : ContDiff ℝ ∞ (fun y : E × ℝ => FlatCutoff.edge c y.2 / y.2 ^ j) :=
    (FlatCutoff.edge_div_pow_contDiff hc j).comp contDiff_snd
  have hE : ∀ k ≤ i,
      ‖iteratedFDeriv ℝ k (fun y => FlatCutoff.edge c y.2 / y.2 ^ j) (p, x)‖ ≤
        A * FlatCutoff.edge c x / x ^ N := by
    intro k hk
    exact (norm_iteratedFDeriv_snd_le (FlatCutoff.edge_div_pow_contDiff hc j) k (p, x)).trans
      (hF k (hk.trans hi) x hx hxd)
  have hG := ParametricKernelBounds.norm_iteratedFDeriv_mul_le_of_bounds hw hB i (p, x)
    (by positivity : 0 ≤ A * FlatCutoff.edge c x / x ^ N) hD.le hE
    (fun k hk => hI k (hk.trans hi) p hp x ⟨hx.le, hxd⟩)
  rw [(show (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) = (2 : ℝ) ^ i by exact_mod_cast sum_range_choose i)] at hG
  change ‖iteratedFDeriv ℝ i (fun y => (FlatCutoff.edge c y.2 / y.2 ^ j) * B y) (p, x)‖ ≤ _
  apply hG.trans
  calc
    _ = ((2 : ℝ) ^ i * A * D) * FlatCutoff.edge c x / x ^ N := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi) hA.le)
            hD.le) he) (pow_nonneg hx.le N)

theorem edge_div_pow_iteratedFDeriv_zero {c} (hc : 0 < c) j n :
    iteratedFDeriv ℝ n (fun x => FlatCutoff.edge c x / x ^ j) 0 = 0 := by
  apply norm_eq_zero.1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, edge_div_pow_eq_polynomial,
    FlatCutoff.iteratedDeriv_polynomialEdge hc (X ^ j) n, FlatCutoff.polynomialEdge_zero, norm_zero]

end Joint

section MixedDerivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end MixedDerivatives

section VectorCoefficients

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The vector-valued local version needs only genuine smoothness on an open
neighborhood of the compact parameter-coordinate region. -/
theorem edge_smul_iteratedFDeriv_bound_on {c} (hc : 0 < c) j
    {B : E × ℝ → F} {V} (hV : IsOpen V) (hB : ContDiffOn ℝ ∞ B V)
    {S} (hS : IsCompact S) n {d} (hd : 0 < d)
    (hSV : S ×ˢ Icc (0 : ℝ) d ⊆ V) :
    ∃ C, 0 < C ∧ ∃ N, ∀ i ≤ n, ∀ p ∈ S, ∀ x, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (fun y =>
        (FlatCutoff.edge c y.2 / y.2 ^ j) • B y) (p, x)‖ ≤
          C * FlatCutoff.edge c x / x ^ N := by
  obtain ⟨A, hA, N, hF⟩ := edge_div_pow_jets_bound hc j n hd
  obtain ⟨D, hD, hH⟩ : ∃ C, 0 < C ∧ ∀ i ≤ n, ∀ p ∈ S, ∀ x ∈ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B (p, x)‖ ≤ C := by
    choose C hC hG using (show ∀ i, ∃ C, 0 ≤ C ∧ ∀ y ∈ S ×ˢ Icc (0 : ℝ) d,
        ‖iteratedFDeriv ℝ i B y‖ ≤ C by
        intro i
        obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn ((show ContinuousOn (iteratedFDeriv ℝ i B) V by
            intro y hy
            exact ((hB.contDiffAt (hV.mem_nhds hy)).iteratedFDeriv_right
                (WithTop.coe_le_coe.2 le_top) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i B) y).continuousAt.continuousWithinAt).mono hSV)
        exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩)
    refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, ?_, ?_⟩
    · grind [Finset.sum_nonneg]
    · intro i hi p hp x hx
      have hs := Finset.single_le_sum (fun i _ => hC i)
        (Finset.mem_range.2 (lt_succ_of_le hi))
      exact (hG i (p, x) ⟨hp, hx⟩).trans (by linarith)
  refine ⟨(2 : ℝ) ^ n * A * D, by positivity, N, ?_⟩
  intro i hi p hp x hx hxd
  have he := FlatCutoff.edge_nonneg c x
  have hy : (p, x) ∈ V := hSV ⟨hp, hx.le, hxd⟩
  have hE := norm_iteratedFDerivWithin_smul_le ((FlatCutoff.edge_div_pow_contDiff hc j).comp contDiff_snd : ContDiff ℝ ∞ (fun y => FlatCutoff.edge c y.2 / y.2 ^ j)).contDiffOn hB hV.uniqueDiffOn hy (nat_le_infty i)
  simp [iteratedFDerivWithin_of_isOpen _ hV hy] at hE
  apply hE.trans
  calc
    _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
        (A * FlatCutoff.edge c x / x ^ N) * D := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((show ∀ k ≤ i,
      ‖iteratedFDeriv ℝ k (fun y => FlatCutoff.edge c y.2 / y.2 ^ j) (p, x)‖ ≤
        A * FlatCutoff.edge c x / x ^ N by
            intro k hk
            exact (norm_iteratedFDeriv_snd_le (FlatCutoff.edge_div_pow_contDiff hc j) k (p, x)).trans
              (hF k (hk.trans hi) x hx hxd)) k (le_of_lt_succ (Finset.mem_range.1 hk) : k ≤ i)) (cast_nonneg _))
        (hH (i - k) ((sub_le i k).trans hi) p hp x ⟨hx.le, hxd⟩)
        (norm_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ i * A * D) * FlatCutoff.edge c x / x ^ N := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      rw [(show (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) = (2 : ℝ) ^ i by exact_mod_cast sum_range_choose i)]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi) hA.le)
            hD.le) he) (pow_nonneg hx.le N)

end VectorCoefficients

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Products

end NavierStokes.EdgeWeightJets
