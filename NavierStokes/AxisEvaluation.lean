module

public import NavierStokes.AxisWeightEstimates
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Evaluation of the complete axis coefficient space

The evaluation series is constructed from the actual coefficient functions.
Its mixed derivative series are proved convergent before their derivatives
and smoothness are established.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates

namespace NavierStokes.AxisEvaluation
open scoped Topology ContDiff BigOperators

def polynomialJet (n k : ℕ) (Y : ℝ) : ℝ :=
  (n.descFactorial k : ℝ) * Y ^ (n - k)

def term (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k m n : ℕ) (p : ℝ × ℝ) : ℝ :=
  polynomialJet n k p.1 * jet I (weight ε) A.1 n m p.2

def mixedSeries (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k m : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑' n, term I ε A k m n p

def profile (I : Window) (ε : ℝ) (A : AxisSpace I ε) (p : ℝ × ℝ) : ℝ :=
  ∑' n, p.1 ^ n * coefficient I (weight ε) A n p.2

theorem mixedSeries_zero I ε A :
    mixedSeries I ε A 0 0 = profile I ε A := by
  funext p
  simp [mixedSeries, profile, term, polynomialJet, coefficient]

/-- A deliberately simple polynomial-geometric majorant. -/
def majorant (ε C R : ℝ) (k m n : ℕ) : ℝ :=
  (C * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((m : ℝ) + 1) ^ m) *
    (((n : ℝ) + 1) ^ (k + m) * (R / 20) ^ n)

theorem weight_upper {ε} (hε : 0 < ε) n m :
    weight ε n m ≤ (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) *
      (((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m) := by
  have hnm : (n : ℝ) + m ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
    nlinarith [show (0 : ℝ) ≤ n by positivity, show (0 : ℝ) ≤ m by positivity,
      mul_nonneg (show (0 : ℝ) ≤ n by positivity) (show (0 : ℝ) ≤ m by positivity)]
  have hA : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
    have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ n by positivity]
    have hm : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ m by positivity]
    nlinarith only [hnm, hn, hm]
  unfold weight
  calc
    _ ≤ (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((n + m).choose m : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      have hn : 0 ≤ (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) *
          ((n + m).choose m : ℝ) := by positivity
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (show ((n + m).choose m : ℝ) ≤ ((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m by
        calc
          _ ≤ ((n : ℝ) + m) ^ m := (by exact_mod_cast Nat.choose_le_pow (n + m) m : ((n + m).choose m : ℝ) ≤ ((n : ℝ) + m) ^ m)
          _ ≤ (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ m := by gcongr
          _ = _ := mul_pow _ _ _) (by positivity)

theorem polynomialJet_bound {R Y} (hR : 1 ≤ R) (hY : |Y| ≤ R) n k :
    |polynomialJet n k Y| ≤ ((n : ℝ) + 1) ^ k * R ^ n := by
  have hd : (n.descFactorial k : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
    have hdn : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow n k
    exact hdn.trans (by gcongr; linarith)
  have hp : |Y| ^ (n - k) ≤ R ^ n := by
    calc
      _ ≤ R ^ (n - k) := by gcongr
      _ ≤ R ^ n := pow_le_pow_right₀ hR (Nat.sub_le n k)
  simp only [polynomialJet, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ n.descFactorial k by positivity), abs_pow]
  exact mul_le_mul hd hp (by positivity) (by positivity)

theorem term_bound I {ε R} (hε : 0 < ε) (hR : 1 ≤ R)
    A k m n {p} (hp : |p.1| ≤ R) :
    ‖term I ε A k m n p‖ ≤ majorant ε ‖A‖ R k m n := by
  rw [term, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (((n : ℝ) + 1) ^ k * R ^ n) * (weight ε n m * ‖A‖) :=
      mul_le_mul (polynomialJet_bound hR hp n k) (by simpa only [abs_of_pos (weight_pos hε n m)] using abs_jet_le I (weight ε) A n m p.2 : |jet I (weight ε) A.1 n m p.2| ≤ weight ε n m * ‖A‖) (abs_nonneg _)
        (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    _ ≤ (((n : ℝ) + 1) ^ k * R ^ n) *
      (((1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) *
        (((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m)) * ‖A‖) := by
      gcongr
      exact weight_upper hε n m
    _ = _ := by
      unfold majorant
      simp only [pow_add, div_pow, one_pow]
      ring

theorem summable_majorant {ε C R} (hR : 1 ≤ R) (hR20 : R < 20) k m :
    Summable (majorant ε C R k m) := by
  have hr : 0 < R / 20 := by positivity
  have hr1 : ‖R / 20‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr]; linarith
  have hs : Summable (fun n => ((n + 1 : ℕ) : ℝ) ^ (k + m) * (R / 20) ^ (n + 1)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (k + m) hr1).comp_injective
      (show Function.Injective (fun n => n + 1) by intro n j hj; exact Nat.add_right_cancel hj)
  have ht : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (k + m) * (R / 20) ^ n) := by
    simpa only [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc,
      mul_inv_cancel₀ hr.ne', mul_one] using hs.mul_right (R / 20)⁻¹
  exact ht.mul_left _

theorem summable_term I {ε R} (hε : 0 < ε)
    (hR : 1 ≤ R) (hR20 : R < 20) A k m
    {p} (hp : |p.1| ≤ R) : Summable (term I ε A k m · p) :=
  .of_norm_bounded (summable_majorant hR hR20 k m) (term_bound I hε hR A k m · hp)

def strip (I : Window) (R : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-R) R ×ˢ Ioo I.left I.right

theorem strip_isOpen I R : IsOpen (strip I R) :=
  isOpen_Ioo.prod isOpen_Ioo

def linearForm (u v : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  u • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

attribute [local simp] linearForm

/-- Actual joint differentiation of every mixed derivative series. -/
theorem mixedSeries_hasFDerivAt I {ε} (hε : 0 < ε)
    A k m {p} (hp : p ∈ strip I 20) :
    HasFDerivAt (mixedSeries I ε A k m)
      (linearForm (mixedSeries I ε A (k + 1) m p) (mixedSeries I ε A k (m + 1) p)) p := by
  obtain ⟨R, hR, hA⟩ := exists_between (max_lt (by norm_num) (abs_lt.2 hp.1) : max 1 |p.1| < 20)
  have hpR : p ∈ strip I R :=
    ⟨abs_lt.1 ((le_max_right 1 |p.1|).trans_lt hR), hp.2⟩
  exact (fun I {ε R : ℝ} (hε : 0 < ε)
      (hR : 1 ≤ R) (hA : R < 20) A (k m : ℕ)
      {p : ℝ × ℝ} (hp : p ∈ strip I R) ↦ show HasFDerivAt (mixedSeries I ε A k m)
        (linearForm (mixedSeries I ε A (k + 1) m p) (mixedSeries I ε A k (m + 1) p)) p by
      have hpR : |p.1| ≤ R := (abs_lt.2 hp.1).le
      have hu := (summable_majorant (ε := ε) (C := ‖A‖) hR hA (k + 1) m).add
        (summable_majorant (ε := ε) (C := ‖A‖) hR hA k (m + 1))
      have hd := hasFDerivAt_tsum_of_isPreconnected (f := fun n => term I ε A k m n)
        (f' := fun n x => linearForm (term I ε A (k + 1) m n x) (term I ε A k (m + 1) n x))
        hu (strip_isOpen I R) ((fun I R ↦ (isPreconnected_Ioo.prod isPreconnected_Ioo : IsPreconnected (strip I R))) I R)
        (fun n x hx => (fun I ε A (k m n : ℕ)
          {p : ℝ × ℝ} (hp : p.2 ∈ Ioo I.left I.right) ↦ show HasFDerivAt (term I ε A k m n)
            (linearForm (term I ε A (k + 1) m n p) (term I ε A k (m + 1) n p)) p by
            have hη := (hasDerivAt_jet_interior I (weight ε) A n m hp).comp_hasFDerivAt p
              (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
            change HasFDerivAt (fun x => polynomialJet n k x.1 * jet I (weight ε) A.1 n m x.2) _ p
            convert! (((fun Y ↦ show HasDerivAt (polynomialJet n k) (polynomialJet n (k + 1) Y) Y by
                  have hd := (hasDerivAt_pow (n - k) Y).const_mul (n.descFactorial k : ℝ)
                  change HasDerivAt (fun x => (n.descFactorial k : ℝ) * x ^ (n - k)) _ Y
                  convert! hd using 1
                  simp only [polynomialJet, Nat.descFactorial_succ, Nat.cast_mul]
                  rw [show n - (k + 1) = n - k - 1 by omega]
                  ring) p.1).comp_hasFDerivAt p
                (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).mul hη using 1
            apply ContinuousLinearMap.ext
            intro v
            simp [term]
            ring) I ε A k m n hx.2)
        (fun n x hx => ((fun (u v : ℝ) ↦ show ‖linearForm u v‖ ≤ |u| + |v| by
            apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
            intro x
            calc
              ‖linearForm u v x‖ = |u * x.1 + v * x.2| := rfl
              _ ≤ |u * x.1| + |v * x.2| := abs_add_le _ _
              _ = |u| * ‖x.1‖ + |v| * ‖x.2‖ := by simp only [abs_mul, Real.norm_eq_abs]
              _ ≤ |u| * ‖x‖ + |v| * ‖x‖ := add_le_add
                (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg _))
              _ = (|u| + |v|) * ‖x‖ := by ring) _ _).trans (add_le_add
          (term_bound I hε hR A (k + 1) m n (abs_lt.2 hx.1).le)
          (term_bound I hε hR A k (m + 1) n (abs_lt.2 hx.1).le)))
        hp (summable_term I hε hR hA A k m hpR) hp
      rw [(fun {u v : ℕ → ℝ} (hu : Summable u) (hv : Summable v) ↦ show (∑' n, linearForm (u n) (v n)) = linearForm (∑' n, u n) (∑' n, v n) by
          unfold linearForm
          simp only [Summable.tsum_add (hu.smul_const _) (hv.smul_const _), hu.tsum_smul_const, hv.tsum_smul_const]) (summable_term I hε hR hA A (k + 1) m hpR)
        (summable_term I hε hR hA A k (m + 1) hpR)] at hd
      exact hd) I hε ((le_max_left 1 |p.1|).trans hR.le : 1 ≤ R) hA A k m hpR

theorem mixedSeries_contDiffAt_nat I {ε} (hε : 0 < ε)
    A (r : ℕ) :
    ∀ (k m : ℕ) (p : ℝ × ℝ), p ∈ strip I 20 →
      ContDiffAt ℝ r (mixedSeries I ε A k m) p := by
  induction r with
  | zero =>
      intro k m p hp
      refine contDiffAt_zero.2 ⟨strip I 20, (strip_isOpen I 20).mem_nhds hp, ?_⟩
      intro x hx
      exact (mixedSeries_hasFDerivAt I hε A k m hx).continuousAt.continuousWithinAt
  | succ r ih =>
      intro k m p hp
      apply contDiffAt_succ_iff_hasFDerivAt.2
      refine ⟨fun x => linearForm (mixedSeries I ε A (k + 1) m x)
        (mixedSeries I ε A k (m + 1) x), ?_, ?_⟩
      · exact ⟨strip I 20, (strip_isOpen I 20).mem_nhds hp,
          fun x hx => mixedSeries_hasFDerivAt I hε A k m hx⟩
      · exact ((ih (k + 1) m p hp).smul contDiffAt_const).add
          ((ih k (m + 1) p hp).smul contDiffAt_const)

/-- The evaluated profile is jointly smooth. This is a consequence of the
proved derivative equations, not an assumed property of the infinite sum. -/
theorem mixedSeries_smooth I {ε} (hε : 0 < ε)
    A k m {p} (hp : p ∈ strip I 20) :
    ContDiffAt ℝ ∞ (mixedSeries I ε A k m) p := by grind [contDiffAt_infty, mixedSeries_contDiffAt_nat]

theorem profile_smooth I {ε} (hε : 0 < ε)
    A : ContDiffOn ℝ ∞ (profile I ε A) (strip I 20) := by
  rw [← mixedSeries_zero]
  intro p hp
  exact (mixedSeries_smooth I hε A 0 0 hp).contDiffWithinAt

theorem mixedSeries_hasDerivAt_Y I {ε} (hε : 0 < ε)
    A k m {Y η}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    HasDerivAt (fun y => mixedSeries I ε A k m (y, η))
      (mixedSeries I ε A (k + 1) m (Y, η)) Y := by
  have hd := mixedSeries_hasFDerivAt I hε A k m (p := (Y, η)) ⟨hY, hη⟩
  simpa [Function.comp_def] using hd.comp_hasDerivAt Y
    ((hasDerivAt_id Y).prodMk (hasDerivAt_const Y η))

theorem mixedSeries_hasDerivAt_eta I {ε} (hε : 0 < ε)
    A k m {Y η}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    HasDerivAt (fun x => mixedSeries I ε A k m (Y, x))
      (mixedSeries I ε A k (m + 1) (Y, η)) η := by
  have hd := mixedSeries_hasFDerivAt I hε A k m (p := (Y, η)) ⟨hY, hη⟩
  simpa [Function.comp_def] using hd.comp_hasDerivAt η
    ((hasDerivAt_const η Y).prodMk (hasDerivAt_id η))

theorem iteratedDeriv_Y I {ε} (hε : 0 < ε)
    A k m r {Y η}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    iteratedDeriv r (fun y => mixedSeries I ε A k m (y, η)) Y =
      mixedSeries I ε A (k + r) m (Y, η) := by
  induction r generalizing Y with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ]
      rw [(show (iteratedDeriv r (fun y => mixedSeries I ε A k m (y, η))) =ᶠ[𝓝 Y]
          (fun y => mixedSeries I ε A (k + r) m (y, η)) by
          filter_upwards [Ioo_mem_nhds hY.1 hY.2] with y hy
          exact ih hy).deriv_eq, (mixedSeries_hasDerivAt_Y I hε A (k + r) m hY hη).deriv]
      simp only [Nat.add_assoc]

theorem iteratedDeriv_eta I {ε} (hε : 0 < ε)
    A k m r {Y η}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    iteratedDeriv r (fun x => mixedSeries I ε A k m (Y, x)) η =
      mixedSeries I ε A k (m + r) (Y, η) := by
  induction r generalizing η with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ]
      rw [(show (iteratedDeriv r (fun x => mixedSeries I ε A k m (Y, x))) =ᶠ[𝓝 η]
          (fun x => mixedSeries I ε A k (m + r) (Y, x)) by
          filter_upwards [Ioo_mem_nhds hη.1 hη.2] with x hx
          exact ih hx).deriv_eq, (mixedSeries_hasDerivAt_eta I hε A k (m + r) hY hη).deriv]
      simp only [Nat.add_assoc]

/-- The series is the actual mixed derivative of the evaluated profile. -/
theorem mixed_derivative_profile I {ε} (hε : 0 < ε)
    A k m {Y η}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    iteratedDeriv m (fun x => iteratedDeriv k (fun y => profile I ε A (y, x)) Y) η =
      ∑' n, (n.descFactorial k : ℝ) * Y ^ (n - k) *
        jet I (weight ε) A.1 n m η := by
  rw [← mixedSeries_zero]
  rw [(show (fun x => iteratedDeriv k (fun y => mixedSeries I ε A 0 0 (y, x)) Y) =ᶠ[𝓝 η]
        (fun x => mixedSeries I ε A k 0 (Y, x)) by
      filter_upwards [Ioo_mem_nhds hη.1 hη.2] with x hx
      simpa only [Nat.zero_add] using iteratedDeriv_Y I hε A 0 0 k hY hx).iteratedDeriv_eq m, iteratedDeriv_eta I hε A k 0 m hY hη]
  simp only [Nat.zero_add, mixedSeries, term, polynomialJet]

def jetBound (ε R : ℝ) (k m : ℕ) : ℝ := ∑' n, majorant ε 1 R k m n

theorem jetBound_nonneg {ε R} (hε : 0 < ε) (hR : 1 ≤ R) k m :
    0 ≤ jetBound ε R k m := by
  apply tsum_nonneg
  intro n
  unfold majorant
  positivity

/-- The evaluated mixed derivatives depend boundedly on the coefficient
space norm, uniformly on every smaller radial interval. -/
theorem mixedSeries_bound I {ε R} (hε : 0 < ε)
    (hR : 1 ≤ R) (hR20 : R < 20) A k m
    {p} (hp : |p.1| ≤ R) :
    ‖mixedSeries I ε A k m p‖ ≤ jetBound ε R k m * ‖A‖ := by
  calc
    _ ≤ ∑' n, majorant ε ‖A‖ R k m n :=
      tsum_of_norm_bounded (summable_majorant hR hR20 k m).hasSum
        (term_bound I hε hR A k m · hp)
    _ = jetBound ε R k m * ‖A‖ := by
      rw [(funext (fun n => (fun (ε C R : ℝ) (k m n : ℕ) ↦ show majorant ε C R k m n = C * majorant ε 1 R k m n by
          unfold majorant
          ring) ε ‖A‖ R k m n) : (majorant ε ‖A‖ R k m ·) =
          (‖A‖ * majorant ε 1 R k m ·))]
      rw [tsum_mul_left]
      exact mul_comm _ _

/-- Absolute convergence holds at every point of the radius-20 domain. -/
theorem mixedSeries_summable I {ε} (hε : 0 < ε)
    A k m {p} (hp : |p.1| < 20) :
    Summable (term I ε A k m · p) :=
  summable_term I hε (le_max_left 1 |p.1|) (max_lt (by norm_num) hp) A k m
    (le_max_right 1 |p.1|)

theorem profile_hasSum I {ε} (hε : 0 < ε)
    (A : AxisSpace I ε) {p} (hp : |p.1| < 20) :
    HasSum (fun n => p.1 ^ n * coefficient I (weight ε) A n p.2) (profile I ε A p) := by
  simpa only [term, polynomialJet, Nat.descFactorial_zero, Nat.cast_one, Nat.sub_zero,
    one_mul, coefficient, mixedSeries, profile] using (mixedSeries_summable I hε A 0 0 hp).hasSum

theorem mixedSeries_add I {ε} (hε : 0 < ε)
    A B k m {p} (hp : |p.1| < 20) :
    mixedSeries I ε (A + B) k m p = mixedSeries I ε A k m p + mixedSeries I ε B k m p := by
  simp only [mixedSeries, (fun I ε (A B : AxisSpace I ε) (k m n : ℕ) p ↦ show term I ε (A + B) k m n p = term I ε A k m n p + term I ε B k m n p by simp only [term, Submodule.coe_add, jet_add, mul_add])]
  exact (mixedSeries_summable I hε A k m hp).tsum_add (mixedSeries_summable I hε B k m hp)

theorem mixedSeries_smul I ε c
    A k m p :
    mixedSeries I ε (c • A) k m p = c * mixedSeries I ε A k m p := by grind [mixedSeries, tsum_mul_left, term, Submodule.coe_smul, jet_smul]

theorem mixedSeries_sub I {ε} (hε : 0 < ε)
    A B k m {p} (hp : |p.1| < 20) :
    mixedSeries I ε (A - B) k m p = mixedSeries I ε A k m p - mixedSeries I ε B k m p := by
  simp only [mixedSeries, (fun I ε (A B : AxisSpace I ε) (k m n : ℕ) p ↦ show term I ε (A - B) k m n p = term I ε A k m n p - term I ε B k m n p by simp only [term, Submodule.coe_sub, jet_sub, mul_sub])]
  exact (mixedSeries_summable I hε A k m hp).tsum_sub (mixedSeries_summable I hε B k m hp)

def evaluationLinearMap (I : Window) {ε : ℝ} (hε : 0 < ε)
    (k m : ℕ) (p : ℝ × ℝ) (hp : |p.1| < 20) : AxisSpace I ε →ₗ[ℝ] ℝ where
  toFun A := mixedSeries I ε A k m p
  map_add' A B := mixedSeries_add I hε A B k m hp
  map_smul' c A := by simpa using mixedSeries_smul I ε c A k m p

/-- Bounded evaluation of each actual mixed derivative from the complete
coefficient space. The constant is uniform in the parameter coordinate. -/
def evaluationCLM (I : Window) {ε R : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R) (hR20 : R < 20) (k m : ℕ) (p : ℝ × ℝ) (hp : |p.1| ≤ R) :
    AxisSpace I ε →L[ℝ] ℝ :=
  (evaluationLinearMap I hε k m p (hp.trans_lt hR20)).mkContinuous (jetBound ε R k m)
    (mixedSeries_bound I hε hR hR20 · k m hp)

@[simp] theorem evaluationCLM_apply I {ε R} hε
    hR hR20 k m p (hp : |p.1| ≤ R)
    A :
    evaluationCLM I hε hR hR20 k m p hp A = mixedSeries I ε A k m p := rfl

/-- Norm convergence in the coefficient space controls every evaluated jet
uniformly throughout a smaller radial interval. -/
theorem mixedSeries_sub_bound I {ε R} (hε : 0 < ε)
    (hR : 1 ≤ R) (hR20 : R < 20) A B k m
    {p} (hp : |p.1| ≤ R) :
    ‖mixedSeries I ε A k m p - mixedSeries I ε B k m p‖ ≤
      jetBound ε R k m * ‖A - B‖ := by grind [mixedSeries_sub I hε A B k m (hp.trans_lt hR20), mixedSeries_sub, hp.trans_lt, mixedSeries_bound]

end NavierStokes.AxisEvaluation
