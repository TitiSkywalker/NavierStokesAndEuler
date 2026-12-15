module

public import Euler.CylinderSobolevSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Euler.ClosedTranslationGraph

set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Actual ordered parameter derivatives and their factorial word sums

The parameter estimates are stated for the genuine iterated Fréchet
derivative. Evaluation on an ordered family of directions gives the mixed
word derivative. Summing all words changes the radius by one fixed alphabet
factor, independent of the derivative order and factorial shift.
-/

noncomputable section

namespace EulerParameterWordGevrey

open Finset EulerGevrey

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The actual mixed differential evaluated on an ordered word of directions. -/
def wordDerivative (directions : ι → P) (f : P → E) {n : ℕ} (w : Fin n → ι) (x : P) : E :=
  iteratedFDeriv ℝ n f x (fun j => directions (w j))

/-- The sum of the actual norms over all ordered words. -/
def wordSum (directions : ι → P) (f : P → E) (n : ℕ) (x : P) : ℝ :=
  ∑ w : Fin n → ι, ‖wordDerivative directions f w x‖

omit [Fintype ι] in
/-- Unit directions do not enlarge the norm of the actual differential. -/
theorem wordDerivative_norm (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (f : P → E) {n : ℕ} (w : Fin n → ι) (x : P) :
    ‖wordDerivative directions f w x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  have hp : (∏ j : Fin n, ‖directions (w j)‖) ≤ 1 :=
    prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hd (w j))
  exact ((iteratedFDeriv ℝ n f x).le_opNorm (fun j => directions (w j))).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (norm_nonneg _))

/-- Summing the actual word norms costs precisely the number of words. -/
theorem wordSum_le (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (f : P → E) (n : ℕ) (x : P) :
    wordSum directions f n x ≤ (Fintype.card ι : ℝ)^n * ‖iteratedFDeriv ℝ n f x‖ := by
  have h := sum_le_sum (fun (w : Fin n → ι) (_ : w ∈ univ) => wordDerivative_norm directions hd f w x)
  simpa only [wordSum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] using h

/-- The actual word sum has a factorial bound with one dimension-dependent radius enlargement. -/
theorem wordSum_gevrey (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (f : P → E) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*majorant R d n)
    (n : ℕ) (x : P) :
    wordSum directions f n x ≤
      C * majorant (max 1 (Fintype.card ι : ℝ) * R) d n := by
  let m : ℝ := max 1 (Fintype.card ι : ℝ)
  have hm : 1 ≤ m := le_max_left _ _
  have hcard : (Fintype.card ι : ℝ) ≤ m := le_max_right _ _
  have hpow : (Fintype.card ι : ℝ)^n ≤ m^(n+d) :=
    (pow_le_pow_left₀ (by positivity) hcard n).trans
      (pow_le_pow_right₀ hm (Nat.le_add_right n d))
  have hM : 0 ≤ majorant R d n := majorant_nonneg R hR d n
  calc
    wordSum directions f n x ≤ (Fintype.card ι : ℝ)^n * ‖iteratedFDeriv ℝ n f x‖ :=
      wordSum_le directions hd f n x
    _ ≤ (Fintype.card ι : ℝ)^n * (C*majorant R d n) :=
      mul_le_mul_of_nonneg_left (hb n x) (by positivity)
    _ ≤ m^(n+d) * (C*majorant R d n) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg hC hM)
    _ = C*majorant (m*R) d n := by simp only [majorant]; ring

end EulerParameterWordGevrey

end
end

-- merged from Euler/ParameterWordCalculus.lean
section
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Actual directional word calculus without changing radius

The word derivative and word sum are the existing ordered evaluations of
the genuine iterated Fréchet derivative. Fixed bounded maps commute with
every word and act boundedly on the same sum, without a dimension factor.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E F ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine derivative in one prescribed constant direction. -/
def directional (directions : ι → P) (f : P → E) (i : ι) : P → E :=
  fun x => fderiv ℝ f x (directions i)

theorem directional_contDiff (directions : ι → P) (f : P → E) (hf : ContDiff ℝ ∞ f) (i : ι) :
    ContDiff ℝ ∞ (directional directions f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem wordDerivative_zero (directions : ι → P) (f : P → E)
    (w : Fin 0 → ι) (x : P) : wordDerivative directions f w x = f x :=
  iteratedFDeriv_zero_apply _

/-- Every bounded linear map commutes with the actual ordered spatial derivative. -/
theorem wordDerivative_comp_clm (directions : ι → P) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (L ∘ f) w x = L (wordDerivative directions f w x) :=
  congrArg (fun D : P [×n]→L[ℝ] F => D (fun j => directions (w j)))
    (L.iteratedFDeriv_comp_left (x := x) hf.contDiffAt (by simp))

theorem wordDerivative_add (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (f+g) w x =
      wordDerivative directions f w x+wordDerivative directions g w x :=
  congrArg (fun D : P [×n]→L[ℝ] E => D (fun j => directions (w j)))
    (iteratedFDeriv_add_apply (x := x) (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp)))

theorem wordDerivative_sub (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (f-g) w x =
      wordDerivative directions f w x-wordDerivative directions g w x :=
  congrArg (fun D : P [×n]→L[ℝ] E => D (fun j => directions (w j)))
    (iteratedFDeriv_sub_apply (x := x) (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp)))

/-- Removing the last word letter differentiates the function in that direction first. -/
theorem wordDerivative_snoc (directions : ι → P) (f : P → E) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (w : Fin n → ι) (i : ι) (x : P) :
    wordDerivative directions f (Fin.snoc w i) x =
      wordDerivative directions (directional directions f i) w x := by
  change iteratedFDeriv ℝ (n+1) f x (directions ∘ Fin.snoc w i) = _
  rw [Fin.comp_snoc, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact (wordDerivative_comp_clm directions (ContinuousLinearMap.apply ℝ E (directions i))
    (fderiv ℝ f) (hf.fderiv_right (m := ∞) (by simp)) w x).symm

variable [Fintype ι]

theorem wordSum_zero (directions : ι → P) (f : P → E) (x : P) :
    wordSum directions f 0 x = ‖f x‖ := by
  simp only [wordSum, wordDerivative_zero, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, pow_zero, one_smul]

theorem wordSum_nonneg (directions : ι → P) (f : P → E) (n : ℕ) (x : P) :
    0 ≤ wordSum directions f n x := sum_nonneg (fun _ _ => norm_nonneg _)

/-- The genuine word sum decomposes as the sum of its first directional derivatives. -/
theorem wordSum_succ (directions : ι → P) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : P) :
    wordSum directions f (n+1) x = ∑ i, wordSum directions (directional directions f i) n x := by
  calc
    _ = ∑ z : ι × (Fin n → ι), ‖wordDerivative directions (directional directions f z.1) z.2 x‖ :=
      Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => ι)).symm
        (fun w => ‖wordDerivative directions f w x‖)
        (fun z => ‖wordDerivative directions (directional directions f z.1) z.2 x‖)
        (fun w => by
          change ‖wordDerivative directions f w x‖ =
            ‖wordDerivative directions (directional directions f (w (Fin.last n))) (Fin.init w) x‖
          have h := wordDerivative_snoc directions f hf (Fin.init w) (w (Fin.last n)) x
          simpa only [Fin.snoc_init_self] using congrArg norm h)
    _ = _ := Fintype.sum_prod_type _

/-- A fixed bounded map preserves the radius and factorial shift in the actual word sum. -/
theorem wordSum_comp_clm_le (directions : ι → P) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    wordSum directions (L ∘ f) n x ≤ ‖L‖*wordSum directions f n x := by
  unfold wordSum
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [wordDerivative_comp_clm directions L f hf w x]
  exact L.le_opNorm _

theorem wordSum_add_le (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    wordSum directions (f+g) n x ≤ wordSum directions f n x+wordSum directions g n x := by
  unfold wordSum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [wordDerivative_add directions f g hf hg w x]
  exact norm_add_le _ _

theorem wordSum_sub_le (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    wordSum directions (f-g) n x ≤ wordSum directions f n x+wordSum directions g n x := by
  unfold wordSum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [wordDerivative_sub directions f g hf hg w x]
  exact norm_sub_le _ _

end EulerParameterWordGevrey

end
