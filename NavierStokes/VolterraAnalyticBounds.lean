module

public import NavierStokes.AnalyticCoefficientBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.AC
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Notation
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.MinMax
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Init.WF
public import Init.WFTactics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
open List

@[expose] public section

/-!
# Actual analytic Volterra words for the slow axis recursion

The functions and radial integrals here are genuine functions and Bochner
integrals. The parameter derivative is the actual complex derivative.
-/

noncomputable section

namespace NavierStokes.VolterraAnalyticBounds

open Set Metric MeasureTheory intervalIntegral Complex
open scoped BigOperators NNReal Interval

abbrev Vec := Fin 6 → ℂ
abbrev Field := ℝ → ℂ → Vec
abbrev Coeff := ℝ → ℂ → Matrix (Fin 6) (Fin 6) ℂ

/-- The singular diagonal in the transformed axis equations is
(0, 0, 2, 0, 3, 1), with zero-based component indices. -/
noncomputable def exponent (i : Fin 6) : ℕ :=
  if i.val = 2 then 2 else if i.val = 4 then 3 else if i.val = 5 then 1 else 0

noncomputable def parameterDeriv (F : Field) : Field :=
  fun r z i => deriv (fun w => F r w i) z

/-- Normalized form of the regular inverse. It includes r = 0 without
division by the radial coordinate. -/
noncomputable def radialInverse (F : Field) : Field :=
  fun r z i => r • ∫ t in (0)..(1), (t ^ exponent i) • F (t * r) z i

noncomputable def matrixAction (A : Coeff) (F : Field) : Field :=
  fun r z => (A r z).mulVec (F r z)

/-- False is the multiplication letter; true is the parameter-derivative letter. -/
noncomputable def letter (A₀ A₁ : Coeff) (b : Bool) (F : Field) : Field :=
  radialInverse (if b then matrixAction A₁ (parameterDeriv F) else matrixAction A₀ F)

noncomputable def word (A₀ A₁ : Coeff) : List Bool → Field → Field
  | [], F => F
  | b :: w, F => letter A₀ A₁ b (word A₀ A₁ w F)

/-- Only the last two rows and first four columns may be nonzero. -/
def DerivativeShape (A : Coeff) : Prop :=
  ∀ r z (i j : Fin 6), (i.val < 4 ∨ 4 ≤ j.val) → A r z i j = 0

/-- Vanishing of the first four components as actual functions. -/
def LowZero (F : Field) : Prop :=
  ∀ r z (i : Fin 6), i.val < 4 → F r z i = 0

theorem lowZero_matrixAction {A} (hA : DerivativeShape A) F :
    LowZero (matrixAction A F) := by
  intro r z i hi
  unfold matrixAction Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro j hj
  change A r z i j * F r z j = 0
  rw [hA r z i j (Or.inl hi), zero_mul]

theorem lowZero_parameterDeriv {F} (hF : LowZero F) :
    LowZero (parameterDeriv F) := by
  intro r z i hi
  simp [parameterDeriv, (show (fun w => F r w i) = (fun _ => 0) by
      funext w
      exact hF r w i hi), deriv_const]

theorem matrixAction_lowZero_eq_zero {A} (hA : DerivativeShape A)
    {F} (hF : LowZero F) : matrixAction A F = 0 := by
  funext r z i
  unfold matrixAction Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro j hj
  change A r z i j * F r z j = 0
  by_cases hj4 : j.val < 4
  · rw [hF r z j hj4, mul_zero]
  · rw [hA r z i j (Or.inr (Nat.le_of_not_gt hj4)), zero_mul]

@[simp] theorem radialInverse_zero : radialInverse 0 = 0 := by
  funext r z i
  simp [radialInverse]

@[simp] theorem parameterDeriv_zero : parameterDeriv 0 = 0 := by
  funext r z i
  simp [parameterDeriv]

@[simp] theorem matrixAction_zero A : matrixAction A 0 = 0 := by
  funext r z i
  simp [matrixAction, Matrix.mulVec]

@[simp] theorem letter_zero A₀ A₁ b : letter A₀ A₁ b 0 = 0 := by
  cases b <;> simp [letter]

theorem derivativeLetter_lowZero A₀ {A₁}
    (hA : DerivativeShape A₁) F : LowZero (letter A₀ A₁ true F) := (fun {F : Field} (hF : LowZero F) ↦ show LowZero (radialInverse F) by
      intro r z i hi
      change r • (∫ t : ℝ in (0)..(1), (t ^ exponent i) • F (t * r) z i) = 0
      rw [(show (fun t : ℝ => (t ^ exponent i) • F (t * r) z i) =
          (fun _ : ℝ => (0 : ℂ)) by
          funext t
          rw [hF (t * r) z i hi, smul_zero])]
      simp) (lowZero_matrixAction hA (parameterDeriv F))

theorem derivativeLetter_of_lowZero A₀ {A₁}
    (hA : DerivativeShape A₁) {F} (hF : LowZero F) :
    letter A₀ A₁ true F = 0 := by
  change radialInverse (matrixAction A₁ (parameterDeriv F)) = 0
  rw [matrixAction_lowZero_eq_zero hA (lowZero_parameterDeriv hF), radialInverse_zero]

/-- This is an identity of actual differentiated integral operators.
The proof differentiates identically zero components, so it includes the
terms where the parameter derivative would hit the adjacent coefficient. -/
theorem adjacent_derivative_letters_zero A₀ {A₁}
    (hA : DerivativeShape A₁) F :
    letter A₀ A₁ true (letter A₀ A₁ true F) = 0 := by grind [derivativeLetter_of_lowZero, derivativeLetter_lowZero]

/-- The number of parameter-derivative letters. -/
noncomputable def losses : List Bool → ℕ
  | [] => 0
  | false :: w => losses w
  | true :: w => losses w + 1

/-- Words without consecutive parameter-derivative letters. -/
def GoodWord : List Bool → Prop
  | [] => True
  | false :: w => GoodWord w
  | true :: [] => True
  | true :: false :: w => GoodWord w
  | true :: true :: _ => False

theorem goodWord_losses w (hw : GoodWord w) :
    2 * losses w ≤ w.length + 1 := by
  match w with
  | [] => simp [losses]
  | false :: w =>
      have ih := goodWord_losses w hw
      simp [losses, length_cons]
      omega
  | [true] => simp [losses]
  | true :: false :: w =>
      have ih := goodWord_losses w hw
      simp [losses, length_cons]
      omega
  | true :: true :: w => exact False.elim hw
termination_by w.length

theorem losses_le_half w (hw : GoodWord w) :
    losses w ≤ (w.length + 1) / 2 := by
  have := goodWord_losses w hw
  omega

/-- Forbidden words are identically zero, for arbitrary actual input functions. -/
theorem word_eq_zero_of_not_good A₀ {A₁}
    (hA : DerivativeShape A₁) w (hw : ¬ GoodWord w) F :
    word A₀ A₁ w F = 0 := by
  match w with
  | [] => exact False.elim (hw trivial)
  | false :: w =>
      rw [word, word_eq_zero_of_not_good A₀ hA w hw F, letter_zero]
  | [true] => exact False.elim (hw trivial)
  | true :: false :: w =>
      rw [word, word, word_eq_zero_of_not_good A₀ hA w hw F, letter_zero, letter_zero]
  | true :: true :: w =>
      exact adjacent_derivative_letters_zero A₀ hA (word A₀ A₁ w F)
termination_by w.length

/-- A factorially normalized radial bound on an actual field. -/
def RadialBound (F : Field) (T : ℝ) (c : ℂ) (ρ B : ℝ) (k : ℕ) : Prop :=
  ∀ r ∈ Icc 0 T, ∀ z ∈ closedBall c ρ, ∀ i,
    ‖F r z i‖ ≤ B * r ^ k / (k.factorial : ℝ)

/-- Coordinatewise holomorphy on a neighborhood of the closed parameter disk. -/
def AnalyticField (F : Field) (T : ℝ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T, ∀ i, AnalyticOnNhd ℂ (F r · i) (closedBall c ρ)

/-- A row-sum bound on the actual matrix coefficients. -/
def MatrixBound (A : Coeff) (T : ℝ) (c : ℂ) (ρ M : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T, ∀ z ∈ closedBall c ρ, ∀ i,
    ∑ j, ‖A r z i j‖ ≤ M

theorem RadialBound.mono_radius {F} {T ρ σ B} {c} {k}
    (h : RadialBound F T c σ B k) (hρ : ρ ≤ σ) : RadialBound F T c ρ B k :=
  fun r hr z hz i => h r hr z (closedBall_subset_closedBall hρ hz) i

theorem MatrixBound.mono_radius {A} {T ρ σ M} {c}
    (h : MatrixBound A T c σ M) (hρ : ρ ≤ σ) : MatrixBound A T c ρ M :=
  fun r hr z hz i => h r hr z (closedBall_subset_closedBall hρ hz) i

theorem RadialBound.matrixAction {A} {F} {T ρ B M}
    {c} {k} (hB : 0 ≤ B) (hA : MatrixBound A T c ρ M)
    (hF : RadialBound F T c ρ B k) :
    RadialBound (matrixAction A F) T c ρ (M * B) k := by
  intro r hr z hz i
  change ‖∑ j, A r z i j * F r z j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖A r z i j * F r z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A r z i j‖ * (B * r ^ k / (k.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF r hr z hz j) (norm_nonneg _)
    _ = (∑ j, ‖A r z i j‖) * (B * r ^ k / (k.factorial : ℝ)) := by
      rw [Finset.sum_mul]
    _ ≤ M * (B * r ^ k / (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (hA r hr z hz i)
        (div_nonneg (mul_nonneg hB (pow_nonneg hr.1 _)) (by positivity))
    _ = _ := by ring

/-- The elementary radial integral supplies one full factorial denominator.
No radial analyticity, and no estimate on radial derivatives, is used. -/
theorem RadialBound.radialInverse {F} {T ρ B} {c} {k}
    (hB : 0 ≤ B) (hF : RadialBound F T c ρ B k) :
    RadialBound (radialInverse F) T c ρ B (k + 1) := by
  intro r hr z hz i
  let C : ℝ := B * r ^ k / (k.factorial : ℝ)
  have hi := norm_integral_le_abs_of_norm_le (show ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1),
      ‖(t ^ exponent i) • F (t * r) z i‖ ≤ C * t ^ k by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact (show ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(t ^ exponent i) • F (t * r) z i‖ ≤ C * t ^ k by
          intro t ht
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 _)]
          calc
            t ^ exponent i * ‖F (t * r) z i‖ ≤ 1 * ‖F (t * r) z i‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1 ht.2) (norm_nonneg _)
            _ ≤ B * (t * r) ^ k / (k.factorial : ℝ) := by
              simpa using hF (t * r) (⟨mul_nonneg ht.1 hr.1,
                  (mul_le_mul_of_nonneg_right ht.2 hr.1).trans (by simpa using hr.2)⟩ : t * r ∈ Icc 0 T) z hz i
            _ = C * t ^ k := by dsimp [C]; rw [mul_pow]; ring) t ⟨ht.1.le, ht.2⟩)
    ((continuous_const.fun_mul (continuous_id.fun_pow k)).intervalIntegrable (0 : ℝ) 1)
  rw [(show (∫ t in (0)..(1), C * t ^ k) = C / ((k : ℝ) + 1) by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]), abs_of_nonneg (div_nonneg (div_nonneg (mul_nonneg hB (pow_nonneg hr.1 _)) (by positivity) : 0 ≤ C) (by positivity))] at hi
  change ‖r • (∫ t in (0)..(1), (t ^ exponent i) • F (t * r) z i)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  calc
    _ ≤ r * (C / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hi hr.1
    _ = B * r ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      dsimp [C]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      simp [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Cauchy's first derivative estimate from the actual circle integral. -/
theorem norm_deriv_le {f : ℂ → ℂ} {c} {δ C}
    (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (closedBall c δ))
    (hb : ∀ z ∈ sphere c δ, ‖f z‖ ≤ C) :
    ‖deriv f c‖ ≤ C / δ := by
  let s : ℝ≥0 := ⟨δ, hδ.le⟩
  rw [(show deriv f c = cauchyPowerSeries f c δ 1 (fun _ => 1) by
      have h := (((show DifferentiableOn ℂ f (closedBall c (s : ℝ)) from hf).hasFPowerSeriesOnBall
          (show 0 < s from hδ)).factorial_smul (1 : ℂ) 1).symm
      simp [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one, Nat.factorial_one, one_smul] at h
      exact h)]
  simpa [div_eq_mul_inv, mul_comm] using (show ‖cauchyPowerSeries f c δ 1 (fun _ => 1)‖ ≤ δ⁻¹ * C by
      rw [cauchyPowerSeries_apply]
      calc
        _ ≤ δ * (δ⁻¹ * (δ⁻¹ * C)) :=
          circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hδ.le (show ∀ z ∈ sphere c δ,
          ‖(1 / (z - c)) ^ 1 • (z - c)⁻¹ • f z‖ ≤ δ⁻¹ * (δ⁻¹ * C) by
              intro z hz
              rw [norm_smul, norm_smul, norm_pow, norm_div, norm_one, norm_inv, (show ‖z - c‖ = δ by simpa [mem_sphere, dist_eq_norm] using hz),
                one_div, pow_one]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hb z hz) (inv_nonneg.2 hδ.le))
                (inv_nonneg.2 hδ.le))
        _ = δ⁻¹ * C := by rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul])

theorem nested_closedBall {c z : ℂ} {ρ δ} (hz : z ∈ closedBall c ρ) :
    closedBall z δ ⊆ closedBall c (ρ + δ) := by
  intro w hw
  exact (dist_triangle w z c).trans (by linarith [mem_closedBall.1 hw, mem_closedBall.1 hz])

/-- One real Cauchy loss, on a fixed smaller disk, without any radial loss. -/
theorem RadialBound.parameterDeriv {F} {T ρ δ B} {c} {k}
    (hδ : 0 < δ) (ha : AnalyticField F T c (ρ + δ))
    (hF : RadialBound F T c (ρ + δ) B k) :
    RadialBound (parameterDeriv F) T c ρ (B / δ) k := by
  intro r hr z hz i
  change ‖deriv (F r · i) z‖ ≤ _
  convert! (norm_deriv_le hδ ((ha r hr i).differentiableOn.mono (nested_closedBall hz) : DifferentiableOn ℂ (F r · i) (closedBall z δ)) (fun w hw =>
      hF r hr w (nested_closedBall hz (sphere_subset_closedBall hw)) i)) using 1
  ring

theorem AnalyticField.mono_radius {F} {T ρ σ} {c}
    (h : AnalyticField F T c σ) (hρ : ρ ≤ σ) : AnalyticField F T c ρ :=
  fun r hr i => (h r hr i).mono (closedBall_subset_closedBall hρ)

/-- The exact word estimate. Holomorphy of the finite words is a regularity
input, independently obtained by closure of holomorphic curve-valued maps.
Neither a convergent series nor a solution is assumed. -/
theorem word_radialBound {A₀ A₁} {F} {T σ B M δ} {c}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hA₀ : MatrixBound A₀ T c σ M) (hA₁ : MatrixBound A₁ T c σ M)
    (hF : RadialBound F T c σ B 0)
    (ha : ∀ v, AnalyticField (word A₀ A₁ v F) T c σ)
    w {ρ} (hgap : ρ + (losses w : ℝ) * δ ≤ σ) :
    RadialBound (word A₀ A₁ w F) T c ρ
      (B * M ^ w.length * (δ⁻¹) ^ losses w) w.length := by
  induction w generalizing ρ with
  | nil =>
      simpa [word, losses] using hF.mono_radius (by simpa [losses] using hgap)
  | cons b w ih =>
      have hA : 0 ≤ B * M ^ w.length * (δ⁻¹) ^ losses w := by positivity
      cases b with
      | false =>
          have hg : ρ + (losses w : ℝ) * δ ≤ σ := by simpa [losses] using hgap
          change RadialBound (radialInverse (matrixAction A₀ (word A₀ A₁ w F)))
            T c ρ _ _
          convert! ((((ih hg).matrixAction hA (hA₀.mono_radius (le_trans (le_add_of_nonneg_right
                (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hg : ρ ≤ σ))).radialInverse
              (mul_nonneg hM hA))) using 1
          simp [length_cons, losses, pow_succ]
          ring
      | true =>
          have hg : ρ + δ + (losses w : ℝ) * δ ≤ σ := by
            simp [losses, Nat.cast_add, Nat.cast_one] at hgap
            linarith
          have hr : ρ + δ ≤ σ := le_trans (le_add_of_nonneg_right
            (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hg
          change RadialBound (radialInverse (matrixAction A₁ (parameterDeriv (word A₀ A₁ w F))))
            T c ρ _ _
          convert! ((((ih hg).parameterDeriv hδ ((ha w).mono_radius hr)).matrixAction (div_nonneg hA hδ.le)
              (hA₁.mono_radius ((le_add_of_nonneg_right hδ.le).trans hr))).radialInverse
              (mul_nonneg hM (div_nonneg hA hδ.le))) using 1
          simp [length_cons, losses, pow_succ]
          ring

/-- Half the word length, rounded upward. -/
noncomputable def halfLength (k : ℕ) : ℕ := (k + 1) / 2

/-- A common majorant for every word of length k, including forbidden words. -/
noncomputable def wordMajorant (a b : ℝ) (k : ℕ) : ℝ :=
  a ^ k * (b * (max 1 (halfLength k) : ℕ)) ^ halfLength k / (k.factorial : ℝ)

theorem wordMajorant_nonneg {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) k :
    0 ≤ wordMajorant a b k := by
  unfold wordMajorant
  positivity

/-- Uniform bound on an entire finite radial interval. The strip gap is split
only among the possible derivative letters, and not among all letters. -/
theorem norm_word_le {A₀ A₁} {F} {T ρ σ B M} {c}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hT : 0 ≤ T) (hgap : ρ < σ)
    (hshape : DerivativeShape A₁)
    (hA₀ : MatrixBound A₀ T c σ M) (hA₁ : MatrixBound A₁ T c σ M)
    (hF : RadialBound F T c σ B 0)
    (ha : ∀ v, AnalyticField (word A₀ A₁ v F) T c σ)
    w {r} (hr : r ∈ Icc 0 T)
    {z} (hz : z ∈ closedBall c ρ) i :
    ‖word A₀ A₁ w F r z i‖ ≤
      B * wordMajorant (M * T) (max 1 (σ - ρ)⁻¹) w.length := by
  have hr0 := hr.1
  have hrT := hr.2
  by_cases hw : GoodWord w
  · let p := halfLength w.length
    let q : ℝ := (max 1 p : ℕ)
    let δ : ℝ := (σ - ρ) / q
    have hq : 1 ≤ q := by aesop
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hd : 0 < δ := div_pos (sub_pos.2 hgap) hq0
    have hC : (δ⁻¹) ^ losses w ≤ (max 1 (σ - ρ)⁻¹ * q) ^ p :=
      (pow_le_pow_left₀ (inv_nonneg.2 hd.le) (show δ⁻¹ ≤ max 1 (σ - ρ)⁻¹ * q by
          dsimp [δ]
          rw [inv_div]
          calc
            q / (σ - ρ) = (σ - ρ)⁻¹ * q := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hq0.le) _).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hq : 1 ≤ max 1 (σ - ρ)⁻¹ * q) (losses_le_half w hw : losses w ≤ p))
    calc
      _ ≤ B * M ^ w.length * (δ⁻¹) ^ losses w * r ^ w.length /
          (w.length.factorial : ℝ) := (word_radialBound hB hM hd hA₀ hA₁ hF ha w (show ρ + (losses w : ℝ) * δ ≤ σ by
              have hA := mul_le_mul_of_nonneg_right (show (losses w : ℝ) ≤ q by
                  dsimp [q]
                  exact_mod_cast (losses_le_half w hw).trans (le_max_right 1 p)) hd.le
              rw [(show q * δ = σ - ρ by dsimp [δ]; field_simp)] at hA
              linarith) r hr z hz i)
      _ ≤ B * M ^ w.length * (max 1 (σ - ρ)⁻¹ * q) ^ p * T ^ w.length /
          (w.length.factorial : ℝ) := by gcongr
      _ = _ := by dsimp [wordMajorant, p]; rw [mul_pow]; ring
  · rw [word_eq_zero_of_not_good A₀ hshape w hw F]
    simpa using mul_nonneg hB
      (wordMajorant_nonneg (mul_nonneg hM hT) (le_trans zero_le_one (le_max_left _ _)) w.length)

theorem wordMajorant_mono {a a' b b'} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') k :
    wordMajorant a b k ≤ wordMajorant a' b' k := by
  have ha' : 0 ≤ a' := ha.trans haa
  unfold wordMajorant
  gcongr

/-- Repeating each exponential-series term twice preserves summability. -/
theorem summable_half_exponential x C :
    Summable (fun k => C * (x ^ (k / 2) / ((k / 2).factorial : ℝ))) := by
  let index : ℕ → Fin 2 × ℕ := fun k => (⟨k % 2, Nat.mod_lt _ (by decide)⟩, k / 2)
  exact (show Summable (fun q : Fin 2 × ℕ => C * (x ^ q.2 / (q.2.factorial : ℝ))) by
      exact (show Summable (fun q : Fin 2 × ℕ => ‖C * (x ^ q.2 / (q.2.factorial : ℝ))‖) by
          apply (summable_prod_of_nonneg (f := fun q : Fin 2 × ℕ =>
            ‖C * (x ^ q.2 / (q.2.factorial : ℝ))‖) (fun _ => norm_nonneg _)).2
          exact ⟨fun _ => ((Real.summable_pow_div_factorial x).mul_left C).norm, (hasSum_fintype _).summable⟩).of_norm).comp_injective (i := index) (show Function.Injective index by
      intro m n h
      have h₁ : m % 2 = n % 2 := congrArg (fun q => q.1.val) h
      have h₂ : m / 2 = n / 2 := congrArg Prod.snd h
      omega)

/-- The Cauchy/Volterra majorant is summable for every finite coefficient,
radial, and strip-gap constant. There is no smallness assumption. -/
theorem summable_wordMajorant {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable (wordMajorant a b) := by
  apply Summable.of_nonneg_of_le (wordMajorant_nonneg ha hb) _ (summable_half_exponential ((max 1 a) ^ 2 * max 1 b) (max 1 a * max 1 b))
  intro k
  exact (wordMajorant_mono ha hb (le_max_right _ _) (le_max_right _ _) k).trans
    ((fun {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) k ↦ show wordMajorant a b k ≤
        (a * b) * ((a ^ 2 * b) ^ (k / 2) / ((k / 2).factorial : ℝ)) by
        unfold wordMajorant
        rw [mul_pow]
        calc
          a ^ k * (b ^ halfLength k * ((max 1 (halfLength k) : ℕ) : ℝ) ^ halfLength k) /
              (k.factorial : ℝ) =
              (a ^ k * b ^ halfLength k) *
                (((max 1 (halfLength k) : ℕ) : ℝ) ^ halfLength k / (k.factorial : ℝ)) := by ring
          _ ≤ ((a * b) * (a ^ 2 * b) ^ (k / 2)) *
              (1 / ((k / 2).factorial : ℝ)) :=
            mul_le_mul (show a ^ k * b ^ halfLength k ≤ (a * b) * (a ^ 2 * b) ^ (k / 2) by
                calc
                  _ ≤ a ^ (2 * (k / 2) + 1) * b ^ (k / 2 + 1) :=
                    mul_le_mul (pow_le_pow_right₀ ha (show k ≤ 2 * (k / 2) + 1 by omega)) (pow_le_pow_right₀ hb (show halfLength k ≤ k / 2 + 1 by unfold halfLength; omega))
                      (pow_nonneg (zero_le_one.trans hb : 0 ≤ b) _) (pow_nonneg (zero_le_one.trans ha : 0 ≤ a) _)
                  _ = _ := by rw [pow_succ, pow_succ, pow_mul, mul_pow]; ring) ((show ((max 1 (halfLength k) : ℕ) : ℝ) ^ halfLength k / (k.factorial : ℝ) ≤
         1 / ((k / 2).factorial : ℝ) by
                apply (div_le_div_iff₀ (by positivity) (by positivity)).2
                simpa [one_mul] using
                  (show ((max 1 (halfLength k) : ℕ) : ℝ) ^ halfLength k *
                      ((k / 2).factorial : ℝ) ≤ (k.factorial : ℝ) by
                    exact_mod_cast (show (max 1 (halfLength k)) ^ halfLength k * (k / 2).factorial ≤ k.factorial by
                        calc
                          _ = (k / 2).factorial * (max 1 (halfLength k)) ^ halfLength k := by ac_rfl
                          _ ≤ (k / 2).factorial * (k / 2 + 1).ascFactorial (halfLength k) :=
                            Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show max 1 (halfLength k) ≤ k / 2 + 1 by
                                unfold halfLength
                                omega) _).trans
                              (Nat.pow_succ_le_ascFactorial _ _))
                          _ = _ := by rw [Nat.factorial_mul_ascFactorial, (show k / 2 + halfLength k = k by unfold halfLength; omega)])))) (by positivity) (by positivity)
          _ = _ := by ring) (le_max_left _ _) (le_max_left _ _) k)

/-- The factor 2^k counting all Boolean words is absorbed into the first
majorant constant, so the entire Picard layer is still summable. -/
theorem summable_wordLayers {a b B} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable (fun k => B * (2 : ℝ) ^ k * wordMajorant a b k) := by
  convert! ((summable_wordMajorant (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha) hb).mul_left B) using 1
  ext k
  unfold wordMajorant
  rw [mul_pow]
  ring

end NavierStokes.VolterraAnalyticBounds
