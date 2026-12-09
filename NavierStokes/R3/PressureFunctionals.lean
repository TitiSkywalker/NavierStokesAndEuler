module

public import NavierStokes.R3.PressureTestBounds
public import NavierStokes.R3.RieszLinearityDecay
public import NavierStokes.R3.RieszPairing
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Real

@[expose] public section

/-!
# The pressure-difference functional on Schwartz tests

The coefficients of the velocity terms belong to ordinary `L²`, and the
tensor coefficients belong to `L¹`. All pairings below are actual Lebesgue
integrals. The final functional uses the spatial Laplacian and coordinate
derivatives from the equation, and the double Riesz test operator.
-/


noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NavierStokesR3.PressureFunctionals
open scoped BigOperators

open ProblemStatement Comparison HarmonicTestFunctionals PressureTestBounds

/-- Pairing an `L²` coefficient with a Schwartz test is integrable. -/
theorem integrable_l2_pair {W : Space → ℝ} (hW : MemLp W 2) (ψ : ComplexTest) :
    Integrable (fun x => (W x : ℂ) * ψ x) := by
  apply (hW.norm.integrable_mul (ψ.memLp 2).norm).mono'
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hW.1).mul
      ψ.continuous.aestronglyMeasurable
  · aesop

/-- Cauchy--Schwarz for the actual coefficient/test pairing. -/
theorem norm_l2_pair_le {W : Space → ℝ} (hW : MemLp W 2) (ψ : ComplexTest) :
    ‖∫ x, (W x : ℂ) * ψ x‖ ≤
      sqrt (l2Sq W) * sqrt (l2Sq (ψ : Space → ℂ)) := by
  calc
    ‖∫ x, (W x : ℂ) * ψ x‖ ≤ ∫ x, ‖(W x : ℂ) * ψ x‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ x, ‖W x‖ * ‖ψ x‖ := by simp only [norm_mul, Complex.norm_real]
    _ ≤ _ := by
      simpa only [rpow_two, ← sqrt_eq_rpow, l2Sq] using (integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure Space))
          (f := fun x => ‖W x‖) (g := fun x => ‖ψ x‖) HolderConjugate.two_two
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (by simpa using hW.norm) (by simpa using (ψ.memLp 2).norm))

/-- An `L¹` coefficient may be paired with any Schwartz test. -/
theorem integrable_l1_pair {g : Space → ℝ} (hg : Integrable g) (ψ : ComplexTest) :
    Integrable (fun x => (g x : ℂ) * ψ x) := by
  have hgc : Integrable (fun x => (g x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hg
  simpa [mul_comm] using (hgc.bdd_mul ψ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_test_le_integral_fourier ψ)))

/-- The canonical pressure pairing is finite for an `L¹` coefficient. -/
theorem integrable_l1_riesz_pair {g : Space → ℝ} (hg : Integrable g)
    i j ψ :
    Integrable (fun x => (g x : ℂ) * rieszTest i j ψ x) :=
  RieszTestOperators.integrable_mul_rieszTest i j ψ
    (Complex.ofRealCLM.integrable_comp hg)

/-- A pointwise test bound gives the usual `L¹` pairing estimate. -/
theorem norm_l1_pair_le_of_bound {g : Space → ℝ} (hg : Integrable g)
    {f : Space → ℂ} (hf : Integrable (fun x => (g x : ℂ) * f x))
    {B} (hB : ∀ x, ‖f x‖ ≤ B) :
    ‖∫ x, (g x : ℂ) * f x‖ ≤ (∫ x, ‖g x‖) * B := by
  calc
    ‖∫ x, (g x : ℂ) * f x‖ ≤ ∫ x, ‖(g x : ℂ) * f x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g x‖ * B := by
      apply integral_mono hf.norm (hg.norm.mul_const B)
      intro x
      change ‖(g x : ℂ) * f x‖ ≤ ‖g x‖ * B
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
    _ = (∫ x, ‖g x‖) * B := integral_mul_const _ _

/-- The ordinary inclusion of Schwartz tests into complex-valued functions. -/
noncomputable def testValueLinear : ComplexTest →ₗ[ℂ] (Space → ℂ) where
  toFun ψ := ψ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Integrating a linear family of tests against a fixed coefficient is linear
when every displayed integrand is integrable. -/
def integralPairLinear (g : Space → ℝ) (T : ComplexTest →ₗ[ℂ] (Space → ℂ))
    (hint : ∀ ψ, Integrable (fun x => (g x : ℂ) * T ψ x)) :
    ComplexTest →ₗ[ℂ] ℂ where
  toFun ψ := ∫ x, (g x : ℂ) * T ψ x
  map_add' ψ φ := by
    simp [map_add, Pi.add_apply, mul_add]
    exact integral_add (hint ψ) (hint φ)
  map_smul' c ψ := by
    simp [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    calc
      (∫ x, (g x : ℂ) * (c * T ψ x)) =
          ∫ x, c * ((g x : ℂ) * T ψ x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = c * ∫ x, (g x : ℂ) * T ψ x := integral_const_mul _ _

/-- The linear `L²` coefficient pairing. -/
def l2PairLinear (W : Space → ℝ) (hW : MemLp W 2) : ComplexTest →ₗ[ℂ] ℂ :=
  integralPairLinear W testValueLinear (integrable_l2_pair hW)

/-- The linear `L¹` coefficient pairing. -/
def l1PairLinear (g : Space → ℝ) (hg : Integrable g) : ComplexTest →ₗ[ℂ] ℂ :=
  integralPairLinear g testValueLinear (integrable_l1_pair hg)

@[simp] theorem l2PairLinear_apply W hW ψ :
    l2PairLinear W hW ψ = ∫ x, (W x : ℂ) * ψ x := rfl

@[simp] theorem l1PairLinear_apply g hg ψ :
    l1PairLinear g hg ψ = ∫ x, (g x : ℂ) * ψ x := rfl

/-- The coefficients are the two time averages of velocity and the time average
of the quadratic tensor in the conservative pressure equation. -/
def averagedPressureDifferenceValue (W0 W1 : Space → ℝ)
    (G : Fin 3 → Fin 3 → Space → ℝ) (k : Fin 3) (ψ : ComplexTest) : ℂ :=
  (∫ x, (W0 x : ℂ) * laplacianCLM ψ x) +
    (∫ x, (W1 x : ℂ) * ψ x) +
    (∑ i, ∫ x, (G k i x : ℂ) * partialCLM i ψ x) +
    ∑ i, ∑ j, pressurePair i j (G i j) (partialCLM k ψ)

theorem l2_pair_laplacian_eq_sum {W : Space → ℝ} (hW : MemLp W 2)
    ψ :
    (∫ x, (W x : ℂ) * laplacianCLM ψ x) =
      ∑ i, ∫ x, (W x : ℂ) * partialCLM i (partialCLM i ψ) x := by
  change l2PairLinear W hW (laplacianCLM ψ) = _
  simp [laplacianCLM, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    map_sum, l2PairLinear_apply]

/-- The actual pressure-difference expression is bounded by the Fourier `H³`
norm, with a constant depending only on the given coefficients. -/
theorem averagedPressureDifferenceValue_bound {W0 W1}
    {G}
    (hW0 : MemLp W0 2) (hW1 : MemLp W1 2)
    (hG : ∀ i j, Integrable (G i j)) k :
    ∃ C, 0 ≤ C ∧ ∀ ψ,
      ‖averagedPressureDifferenceValue W0 W1 G k ψ‖ ≤ C * sqrt (fourierHNormSq 3 ψ) := by
  obtain ⟨B, hB, hH⟩ := exists_uniform_test_bound
  let M := 3 * sqrt (l2Sq W0) + sqrt (l2Sq W1) +
    (∑ i, ∫ x, ‖G k i x‖) +
    ∑ i, ∑ j, ∫ x, ‖G i j x‖
  have hA (i j : Fin 3) : 0 ≤ ∫ x, ‖G i j x‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ ∑ i, ∫ x, ‖G k i x‖ :=
    Finset.sum_nonneg fun i _ => hA k i
  have hI : 0 ≤ ∑ i, ∑ j, ∫ x, ‖G i j x‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  refine ⟨M * B, mul_nonneg (show 0 ≤ M by dsimp [M]; positivity) hB, ?_⟩
  intro ψ
  obtain ⟨hF, hC, hD, hE⟩ := hH ψ
  calc
    ‖averagedPressureDifferenceValue W0 W1 G k ψ‖ ≤ _ := (show ‖averagedPressureDifferenceValue W0 W1 G k ψ‖ ≤
      ‖∫ x, (W0 x : ℂ) * laplacianCLM ψ x‖ +
      ‖∫ x, (W1 x : ℂ) * ψ x‖ +
      ‖∑ i, ∫ x, (G k i x : ℂ) * partialCLM i ψ x‖ +
      ‖∑ i, ∑ j, pressurePair i j (G i j) (partialCLM k ψ)‖ by
        exact (norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _))
    _ ≤ 3 * sqrt (l2Sq W0) * (B * sqrt (fourierHNormSq 3 ψ)) +
        sqrt (l2Sq W1) * (B * sqrt (fourierHNormSq 3 ψ)) +
        (∑ i, ∫ x, ‖G k i x‖) * (B * sqrt (fourierHNormSq 3 ψ)) +
        (∑ i, ∑ j, ∫ x, ‖G i j x‖) *
          (B * sqrt (fourierHNormSq 3 ψ)) :=
      add_le_add (add_le_add (add_le_add ((fun {W : Space → ℝ} (hW : MemLp W 2)
          ψ {B : ℝ}
          (hB : ∀ i : Fin 3,
            sqrt (l2Sq (partialCLM i (partialCLM i ψ) : Space → ℂ)) ≤ B) ↦ show ‖∫ x, (W x : ℂ) * laplacianCLM ψ x‖ ≤ 3 * sqrt (l2Sq W) * B by
          rw [l2_pair_laplacian_eq_sum hW ψ]
          calc
            ‖∑ i, ∫ x, (W x : ℂ) * partialCLM i (partialCLM i ψ) x‖ ≤
                ∑ i, ‖∫ x, (W x : ℂ) * partialCLM i (partialCLM i ψ) x‖ :=
              norm_sum_le _ _
            _ ≤ ∑ _i, sqrt (l2Sq W) * B := by
              apply Finset.sum_le_sum
              intro i _
              exact (norm_l2_pair_le hW (partialCLM i (partialCLM i ψ))).trans
                (mul_le_mul_of_nonneg_left (hB i) (sqrt_nonneg _))
            _ = 3 * sqrt (l2Sq W) * B := by simp [mul_assoc]) hW0 ψ hC) ((norm_l2_pair_le hW1 ψ).trans
          (mul_le_mul_of_nonneg_left hF (sqrt_nonneg _)) : ‖∫ x, (W1 x : ℂ) * ψ x‖ ≤
      sqrt (l2Sq W1) * (B * sqrt (fourierHNormSq 3 ψ)))) (show ‖∑ i, ∫ x, (G k i x : ℂ) * partialCLM i ψ x‖ ≤
        (∑ i, ∫ x, ‖G k i x‖) * (B * sqrt (fourierHNormSq 3 ψ)) by
          calc
            ‖∑ i, ∫ x, (G k i x : ℂ) * partialCLM i ψ x‖ ≤
                ∑ i, ‖∫ x, (G k i x : ℂ) * partialCLM i ψ x‖ :=
              norm_sum_le _ _
            _ ≤ ∑ i, (∫ x, ‖G k i x‖) *
                (B * sqrt (fourierHNormSq 3 ψ)) := by
              apply Finset.sum_le_sum
              intro i _
              exact norm_l1_pair_le_of_bound (hG k i)
                (integrable_l1_pair (hG k i) (partialCLM i ψ)) (hD i)
            _ = _ := by rw [Finset.sum_mul])) (show ‖∑ i, ∑ j, pressurePair i j (G i j) (partialCLM k ψ)‖ ≤
        (∑ i, ∑ j, ∫ x, ‖G i j x‖) *
          (B * sqrt (fourierHNormSq 3 ψ)) by
          calc
            ‖∑ i, ∑ j, pressurePair i j (G i j) (partialCLM k ψ)‖ ≤
                ∑ i, ‖∑ j, pressurePair i j (G i j) (partialCLM k ψ)‖ :=
              norm_sum_le _ _
            _ ≤ ∑ i, ∑ j, ‖pressurePair i j (G i j) (partialCLM k ψ)‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
            _ ≤ ∑ i, ∑ j, (∫ x, ‖G i j x‖) *
                (B * sqrt (fourierHNormSq 3 ψ)) := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              exact norm_l1_pair_le_of_bound (hG i j)
                (integrable_l1_riesz_pair (hG i j) i j (partialCLM k ψ)) (hE i j k)
            _ = _ := by simp [Finset.sum_mul])
    _ = (M * B) * sqrt (fourierHNormSq 3 ψ) := by dsimp [M]; ring

/-- The canonical pressure pairing, as an actual complex-linear map on tests. -/
def pressurePairLinear (i j : Fin 3) (g : Space → ℝ) (hg : Integrable g) :
    ComplexTest →ₗ[ℂ] ℂ :=
  integralPairLinear g (RieszTestOperators.rieszTestLinear i j)
    (integrable_l1_riesz_pair hg i j)

@[simp] theorem pressurePairLinear_apply i j g
    hg ψ :
    pressurePairLinear i j g hg ψ = pressurePair i j g ψ := rfl

/-- The averaged pressure-gradient difference determined by the stated
velocity and quadratic-tensor coefficients. -/
def averagedPressureDifference (W0 W1 : Space → ℝ)
    (G : Fin 3 → Fin 3 → Space → ℝ)
    (hW0 : MemLp W0 2) (hW1 : MemLp W1 2)
    (hG : ∀ i j, Integrable (G i j)) (k : Fin 3) :
    ComplexTest →ₗ[ℂ] ℂ :=
  (l2PairLinear W0 hW0).comp laplacianCLM.toLinearMap +
    l2PairLinear W1 hW1 +
    (∑ i, (l1PairLinear (G k i) (hG k i)).comp (partialCLM i).toLinearMap) +
    ∑ i, ∑ j,
      (pressurePairLinear i j (G i j) (hG i j)).comp (partialCLM k).toLinearMap

@[simp] theorem averagedPressureDifference_apply W0 W1
    G
    hW0 hW1
    (hG : ∀ i j, Integrable (G i j)) k ψ :
    averagedPressureDifference W0 W1 G hW0 hW1 hG k ψ =
      averagedPressureDifferenceValue W0 W1 G k ψ := by aesop

/-- The actual complex-linear functional satisfies a uniform `H³` estimate. -/
theorem averagedPressureDifference_bound {W0 W1}
    {G}
    hW0 hW1
    (hG : ∀ i j, Integrable (G i j)) k :
    ∃ C, 0 ≤ C ∧ ∀ ψ,
      ‖averagedPressureDifference W0 W1 G hW0 hW1 hG k ψ‖ ≤
        C * sqrt (fourierHNormSq 3 ψ) := by simp_all [averagedPressureDifference_apply, averagedPressureDifferenceValue_bound]

end NavierStokesR3.PressureFunctionals
