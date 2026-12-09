module

public import NavierStokes.AxisEvaluation
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
open Real

@[expose] public section

/-!
# Holomorphic parameter extension of the evaluated axis space

The extension is the convergent vertical Taylor series of the genuine compatible
parameter jets. Its Cauchy--Riemann identity follows by termwise differentiation.
-/

noncomputable section

open Set Metric Filter Complex
open scoped Topology ContDiff BigOperators
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates
open NavierStokes.AxisEvaluation

namespace NavierStokes.AxisHolomorphic
open scoped Topology ContDiff BigOperators

/-- The polynomial moment of a geometric series. -/
noncomputable def geometricMoment (q : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) ^ k * q ^ n

theorem summable_geometricMoment {q} (hq : 0 < q) (hq1 : q < 1) k :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * q ^ n) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc,
    mul_inv_cancel₀ hq.ne', mul_one] using ((summable_pow_mul_geometric_of_norm_lt_one k (show ‖q‖ < 1 by simpa only [norm_eq_abs, abs_of_pos hq] using hq1)).comp_injective
        (show Function.Injective (fun n => n + 1) by
          intro a b hab
          exact Nat.add_right_cancel hab)).mul_right q⁻¹

theorem weight_le_core {ε} (hε : 0 < ε) n m :
    weight ε n m ≤ coreWeight ε n m := by
  change coreWeight ε n m / _ ≤ coreWeight ε n m
  exact div_le_self (coreWeight_pos hε n m).le (show (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 by
      have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ n by positivity]
      have hm : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ m by positivity]
      nlinarith)

theorem choose_geometric_le {s} (hs : 0 < s) (hs1 : s < 1) n m :
    ((n + m).choose m : ℝ) * s ^ n ≤ 1 / (1 - s) ^ (m + 1) := by
  have hA := hasSum_choose_mul_geometric_of_norm_lt_one m (show ‖s‖ < 1 by simpa only [norm_eq_abs, abs_of_pos hs] using hs1)
  rw [← hA.tsum_eq]
  exact hA.summable.le_tsum n (fun _ _ => by positivity)

/-- Uniform genuine factorial bounds for all evaluated parameter derivatives.
The positive radius is independent of the fixed radial derivative order `k`. -/
theorem mixedSeries_factorial_bound I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
    k m {p} (hp : |p.1| ≤ R) :
    ‖mixedSeries I ε A k m p‖ ≤
      (‖A‖ / (1 - s) * geometricMoment (R / 20 / s) k) *
        (m.factorial : ℝ) * ((ε * (1 - s))⁻¹) ^ m := by
  have hs0 : 0 < s := lt_trans (by positivity : 0 < R / 20) hs
  have hb : 0 < 1 - s := by linarith
  calc
    _ ≤ ∑' n : ℕ, (‖A‖ / (1 - s) * (m.factorial : ℝ) * ((ε * (1 - s))⁻¹) ^ m) *
        (((n : ℝ) + 1) ^ k * (R / 20 / s) ^ n) :=
      tsum_of_norm_bounded ((summable_geometricMoment (show 0 < R / 20 / s by positivity) ((div_lt_one hs0).2 hs : R / 20 / s < 1) k).mul_left
          (‖A‖ / (1 - s) * (m.factorial : ℝ) * ((ε * (1 - s))⁻¹) ^ m)).hasSum (fun n => (fun I {ε R s : ℝ} (hε : 0 < ε)
      (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
      (k m n : ℕ) {p : ℝ × ℝ} (hp : |p.1| ≤ R) ↦ show ‖term I ε A k m n p‖ ≤
        (‖A‖ / (1 - s) * (m.factorial : ℝ) * ((ε * (1 - s))⁻¹) ^ m) *
          (((n : ℝ) + 1) ^ k * (R / 20 / s) ^ n) by
          have hs0 : 0 < s := lt_trans (by positivity : 0 < R / 20) hs
          have hb : 0 < 1 - s := by linarith
          have hj : |jet I (weight ε) A.1 n m p.2| ≤ weight ε n m * ‖A‖ := by grind [abs_of_pos (weight_pos hε n m), abs_of_pos, weight_pos, abs_jet_le]
          have hc := mul_le_mul_of_nonneg_right (choose_geometric_le hs0 hs1 n m) (show 0 ≤ (R / 20 / s) ^ n by positivity)
          rw [mul_assoc, (show s ^ n * (R / 20 / s) ^ n = (R / 20) ^ n by
              rw [← mul_pow]
              congr 1
              field_simp)] at hc
          rw [term, norm_eq_abs, abs_mul]
          calc
            _ ≤ (((n : ℝ) + 1) ^ k * R ^ n) * (weight ε n m * ‖A‖) :=
              mul_le_mul (polynomialJet_bound hR hp n k) hj (abs_nonneg _) (by positivity)
            _ ≤ (((n : ℝ) + 1) ^ k * R ^ n) * (coreWeight ε n m * ‖A‖) := by
              gcongr
              exact weight_le_core hε n m
            _ = (‖A‖ * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((n : ℝ) + 1) ^ k) *
                (((n + m).choose m : ℝ) * (R / 20) ^ n) := by
              simp only [coreWeight, div_pow, one_pow]
              ring
            _ ≤ (‖A‖ * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((n : ℝ) + 1) ^ k) *
                ((1 / (1 - s) ^ (m + 1)) * (R / 20 / s) ^ n) := by
              gcongr
            _ = _ := by
              simp only [mul_inv_rev, pow_succ, div_eq_mul_inv, mul_inv_rev]
              ring) I hε hR hs hs1 A k m n hp)
    _ = _ := by
      rw [tsum_mul_left]
      unfold geometricMoment
      ring

/-- The rectangle above the real window used by the vertical Taylor series. -/
noncomputable def parameterStrip (I : Window) (a : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo I.left I.right ∧ |z.im| < a / 2}

theorem parameterStrip_isOpen I a : IsOpen (parameterStrip I a) := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Iio.preimage (Complex.continuous_im.abs))

/-- A real-linear map specified by its real and imaginary partial derivatives. -/
noncomputable def complexLinearForm (u v : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight u + imCLM.smulRight v

/-- A vertical Taylor monomial; `c m` is the normalized genuine real jet. -/
noncomputable def verticalTerm (c : ℕ → ℝ → ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (c m z.re : ℂ) * ((z.im : ℂ) * I) ^ m

noncomputable def verticalX (c : ℕ → ℝ → ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ((m : ℂ) + 1) * verticalTerm (fun n => c (n + 1)) m z

noncomputable def verticalY (c : ℕ → ℝ → ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  if m = 0 then 0 else I * verticalX c (m - 1) z

attribute [local simp] verticalY

@[simp] theorem verticalY_zero c z : verticalY c 0 z = 0 := by
  simp

@[simp] theorem verticalY_succ c m z :
    verticalY c (m + 1) z = I * verticalX c m z := by
  simp

/-- The actual complex extension, defined by a Taylor series in the imaginary direction. -/
noncomputable def verticalExtension (c : ℕ → ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' m, verticalTerm c m z

theorem verticalTerm_bound {c} {C a} (hC : 0 ≤ C) (ha : 0 < a)
    {z} (hz : |z.im| ≤ a / 2)
    (hc : ∀ n, ‖c n z.re‖ ≤ C * (a⁻¹) ^ n) m :
    ‖verticalTerm c m z‖ ≤ C * (1 / 2 : ℝ) ^ m := by
  have hi : a⁻¹ * |z.im| ≤ 1 / 2 := by simp_all [inv_mul_eq_div, div_le_iff₀]
  calc
    _ = ‖c m z.re‖ * |z.im| ^ m := by simp [verticalTerm, norm_pow]
    _ ≤ (C * (a⁻¹) ^ m) * |z.im| ^ m := by gcongr; exact hc m
    _ = C * (a⁻¹ * |z.im|) ^ m := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem verticalX_bound {c} {C a} (hC : 0 ≤ C) (ha : 0 < a)
    {z} (hz : |z.im| ≤ a / 2)
    (hc : ∀ n, ‖c n z.re‖ ≤ C * (a⁻¹) ^ n) m :
    ‖verticalX c m z‖ ≤ (C / a) * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
  rw [verticalX, norm_mul, (show ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
      simp)]
  calc
    _ ≤ ((m : ℝ) + 1) * ((C / a) * (1 / 2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left (verticalTerm_bound (div_nonneg hC ha.le) ha hz (show ∀ n, ‖c (n + 1) z.re‖ ≤ (C / a) * (a⁻¹) ^ n by
          intro n
          convert! hc (n + 1) using 1
          simp only [div_eq_mul_inv]
          ring) m)
        (by positivity)
    _ = _ := by ring

theorem verticalY_bound {c} {C a} (hC : 0 ≤ C) (ha : 0 < a)
    {z} (hz : |z.im| ≤ a / 2)
    (hc : ∀ n, ‖c n z.re‖ ≤ C * (a⁻¹) ^ n) m :
    ‖verticalY c m z‖ ≤ 2 * ((C / a) * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) := by
  cases m with
  | zero => simp only [verticalY_zero, norm_zero]; positivity
  | succ m =>
    simp only [verticalY_succ, norm_mul, norm_I, one_mul]
    refine (verticalX_bound hC ha hz hc m).trans ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    linarith [mul_nonneg (div_nonneg hC ha.le) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m)]

theorem summable_verticalTerm {c} {C a} (hC : 0 ≤ C) (ha : 0 < a)
    {z} (hz : |z.im| ≤ a / 2)
    (hc : ∀ n, ‖c n z.re‖ ≤ C * (a⁻¹) ^ n) :
    Summable (verticalTerm c · z) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left C)
  exact verticalTerm_bound hC ha hz hc

theorem summable_verticalX {c} {C a} (hC : 0 ≤ C) (ha : 0 < a)
    {z} (hz : |z.im| ≤ a / 2)
    (hc : ∀ n, ‖c n z.re‖ ≤ C * (a⁻¹) ^ n) :
    Summable (verticalX c · z) := by
  have hs := (summable_geometricMoment (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) 1).mul_left (C / a)
  simp only [pow_one, ← mul_assoc] at hs
  exact .of_norm_bounded hs (verticalX_bound hC ha hz hc)

theorem summable_verticalY {c} {C a} (hC : 0 ≤ C) (ha : 0 < a)
    {z} (hz : |z.im| ≤ a / 2)
    (hc : ∀ n, ‖c n z.re‖ ≤ C * (a⁻¹) ^ n) :
    Summable (verticalY c · z) := by
  have hs := (summable_geometricMoment (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) 1).mul_left (C / a)
  simp only [pow_one, ← mul_assoc] at hs
  exact .of_norm_bounded (hs.mul_left 2) (verticalY_bound hC ha hz hc)

/-- The actual parameter jets of the evaluated profile, divided by their factorials. -/
noncomputable def normalizedJet (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k : ℕ) (Y : ℝ)
    (m : ℕ) (x : ℝ) : ℝ := mixedSeries I ε A k m (Y, x) / (m.factorial : ℝ)

noncomputable def jetConstant (R s : ℝ) (k : ℕ) : ℝ :=
  geometricMoment (R / 20 / s) k / (1 - s)

theorem jetConstant_nonneg {R s} (hR : 1 ≤ R) (hs : R / 20 < s)
    (hs1 : s < 1) k : 0 ≤ jetConstant R s k := by
  have hs0 : 0 < s := lt_trans (by positivity : 0 < R / 20) hs
  exact div_nonneg ((fun {q : ℝ} (hq : 0 ≤ q) ↦ ((tsum_nonneg (fun n => by positivity)) : 0 ≤ geometricMoment q k)) (by positivity)) (by linarith)

theorem normalizedJet_bound I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
    k m {Y} (hY : |Y| ≤ R) x :
    ‖normalizedJet I ε A k Y m x‖ ≤
      (jetConstant R s k * ‖A‖) * ((ε * (1 - s))⁻¹) ^ m := by
  rw [normalizedJet, norm_div, Real.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).2
  calc
    _ ≤ (‖A‖ / (1 - s) * geometricMoment (R / 20 / s) k) *
        (m.factorial : ℝ) * ((ε * (1 - s))⁻¹) ^ m :=
      mixedSeries_factorial_bound I hε hR hs hs1 A k m hY
    _ = _ := by unfold jetConstant; ring

theorem normalizedJet_hasDerivAt_Y I {ε} (hε : 0 < ε)
    A k m {Y x}
    (hY : |Y| < 20) (hx : x ∈ Ioo I.left I.right) :
    HasDerivAt (normalizedJet I ε A k · m x)
      (normalizedJet I ε A (k + 1) Y m x) Y := (mixedSeries_hasDerivAt_Y I hε A k m (abs_lt.1 hY) hx).div_const (m.factorial : ℝ)

/-- The complex extension of the `k`th genuine radial derivative. -/
noncomputable def complexProfile (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k : ℕ) (Y : ℝ) : ℂ → ℂ :=
  verticalExtension (normalizedJet I ε A k Y)

theorem complexProfile_zero_ofReal I ε A (Y x : ℝ) :
    complexProfile I ε A 0 Y (x : ℂ) = (profile I ε A (Y, x) : ℂ) := by
  rw [(fun I ε A
      k (Y x : ℝ) ↦ show complexProfile I ε A k Y (x : ℂ) = (mixedSeries I ε A k 0 (Y, x) : ℂ) by
      rw [complexProfile, (fun c (x : ℝ) ↦ show verticalExtension c (x : ℂ) = (c 0 x : ℂ) by
          unfold verticalExtension
          rw [tsum_eq_single 0]
          · simp [verticalTerm]
          · intro m hm
            simp [verticalTerm, hm])]
      simp [normalizedJet]), mixedSeries_zero]

attribute [local simp] complexLinearForm

/-- Holomorphy of every fixed radial derivative, on one common parameter strip. -/
theorem complexProfile_analytic I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
    k {Y} (hY : |Y| ≤ R) :
    AnalyticOnNhd ℂ (complexProfile I ε A k Y) (parameterStrip I (ε * (1 - s))) := (fun (I : Window) {c : ℕ → ℝ → ℝ} {C a : ℝ}
      (hC : 0 ≤ C) (ha : 0 < a)
      (hderiv : ∀ m x, x ∈ Ioo I.left I.right →
        HasDerivAt (c m) (((m : ℝ) + 1) * c (m + 1) x) x)
      (hbound : ∀ m x, x ∈ Ioo I.left I.right → ‖c m x‖ ≤ C * (a⁻¹) ^ m) ↦ show AnalyticOnNhd ℂ (verticalExtension c) (parameterStrip I a) by
      apply DifferentiableOn.analyticOnNhd _ (parameterStrip_isOpen I a)
      intro z hz
      exact ((fun (I : Window) {c : ℕ → ℝ → ℝ} {C a : ℝ}
          (hC : 0 ≤ C) (ha : 0 < a)
          (hderiv : ∀ m x, x ∈ Ioo I.left I.right →
            HasDerivAt (c m) (((m : ℝ) + 1) * c (m + 1) x) x)
          (hbound : ∀ m x, x ∈ Ioo I.left I.right → ‖c m x‖ ≤ C * (a⁻¹) ^ m)
          {z : ℂ} (hz : z ∈ parameterStrip I a) ↦ show HasDerivAt (verticalExtension c) (∑' m, verticalX c m z) z by
          have hC' : 0 ≤ C / a := div_nonneg hC ha.le
          have hgeom := (summable_geometricMoment (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) 1).mul_left (C / a)
          simp only [pow_one, ← mul_assoc] at hgeom
          have hu := hgeom.mul_left 3
          have hX := summable_verticalX hC ha hz.2.le (fun m => hbound m z.re hz.1)
          have hY := summable_verticalY hC ha hz.2.le (fun m => hbound m z.re hz.1)
          have hd := hasFDerivAt_tsum_of_isPreconnected
            (f := fun m => verticalTerm c m)
            (f' := fun m w => complexLinearForm (verticalX c m w) (verticalY c m w))
            hu (parameterStrip_isOpen I a) ((show Convex ℝ (parameterStrip I a) by
                rw [(show parameterStrip I a =
                    (Complex.reCLM ⁻¹' Ioo I.left I.right) ∩
                      (Complex.imCLM ⁻¹' Ioo (-(a / 2)) (a / 2)) by
                    ext z
                    simp [parameterStrip, abs_lt])]
                exact ((convex_Ioo I.left I.right).linear_preimage Complex.reCLM.toLinearMap).inter
                  ((convex_Ioo (-(a / 2)) (a / 2)).linear_preimage Complex.imCLM.toLinearMap))).isPreconnected
            (fun m w hw => (fun {c : ℕ → ℝ → ℝ} {z : ℂ} (m : ℕ)
              (hc : ∀ n, HasDerivAt (c n) (((n : ℝ) + 1) * c (n + 1) z.re) z.re) ↦ show HasFDerivAt (verticalTerm c m)
                (complexLinearForm (verticalX c m z) (verticalY c m z)) z by
                change HasFDerivAt (fun w : ℂ => (c m w.re : ℂ) * ((w.im : ℂ) * Complex.I) ^ m) _ z
                convert! (Complex.ofRealCLM.hasFDerivAt.comp z
                    ((hc m).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)).mul (((hasDerivAt_pow m ((z.im : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp z ((Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).mul_const
                        Complex.I)) using 1
                apply ContinuousLinearMap.ext
                intro w
                cases m with
                | zero => simp [verticalX, verticalTerm, mul_comm]
                | succ m =>
                  simp [verticalX, verticalTerm, pow_succ]
                  ring) m (fun n => hderiv n w.re hw.1))
            (fun m w hw => ((fun (u v : ℂ) ↦ show ‖complexLinearForm u v‖ ≤ ‖u‖ + ‖v‖ by
                apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
                intro z
                calc
                  ‖complexLinearForm u v z‖ ≤ ‖z.re • u‖ + ‖z.im • v‖ := norm_add_le _ _
                  _ = |z.re| * ‖u‖ + |z.im| * ‖v‖ := by simp only [norm_smul, Real.norm_eq_abs]
                  _ ≤ ‖z‖ * ‖u‖ + ‖z‖ * ‖v‖ := by
                    gcongr
                    · exact Complex.abs_re_le_norm z
                    · exact Complex.abs_im_le_norm z
                  _ = (‖u‖ + ‖v‖) * ‖z‖ := by ring) _ _).trans (by
              have hx := verticalX_bound hC ha hw.2.le (fun n => hbound n w.re hw.1) m
              have hy := verticalY_bound hC ha hw.2.le (fun n => hbound n w.re hw.1) m
              linarith))
            hz (summable_verticalTerm hC ha hz.2.le (fun m => hbound m z.re hz.1)) hz
          rw [(fun {u v : ℕ → ℂ} (hu : Summable u) (hv : Summable v) ↦ show (∑' n, complexLinearForm (u n) (v n)) =
                complexLinearForm (∑' n, u n) (∑' n, v n) by
              let R := ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM
              let S := ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM
              change tsum (fun n : ℕ => R (u n) + S (v n)) = R (tsum u) + S (tsum v)
              simp only [Summable.tsum_add (R.summable hu) (S.summable hv), R.map_tsum hu, S.map_tsum hv]) hX hY, (fun {c : ℕ → ℝ → ℝ} {z : ℂ}
              (hX : Summable (fun m => verticalX c m z))
              (hY : Summable (fun m => verticalY c m z)) ↦ show (∑' m, verticalY c m z) = Complex.I * ∑' m, verticalX c m z by
              rw [hY.tsum_eq_zero_add]
              simp only [verticalY_zero, verticalY_succ, zero_add]
              exact hX.tsum_mul_left Complex.I) hX hY] at hd
          rw [hasDerivAt_iff_hasFDerivAt]
          apply hasFDerivAt_of_restrictScalars ℝ hd
          rw [Complex.restrictScalars_toSpanSingleton']
          ext w
          simp [Complex.real_smul]
          ring) I hC ha hderiv hbound hz).differentiableAt.differentiableWithinAt) I
    (mul_nonneg (jetConstant_nonneg hR hs hs1 k) (norm_nonneg A))
    (mul_pos hε (by linarith))
    (fun m x hx => (fun (I : Window) {ε : ℝ} (hε : 0 < ε)
      (A : AxisSpace I ε) (k m : ℕ) {Y x : ℝ}
      (hY : |Y| < 20) (hx : x ∈ Ioo I.left I.right) ↦ show HasDerivAt (normalizedJet I ε A k Y m)
        (((m : ℝ) + 1) * normalizedJet I ε A k Y (m + 1) x) x by
        convert! ((mixedSeries_hasDerivAt_eta I hε A k m (abs_lt.1 hY) hx).div_const
            (m.factorial : ℝ)) using 1
        unfold normalizedJet
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp) I hε A k m (hY.trans_lt (by linarith) : |Y| < 20) hx)
    (fun m x _ => normalizedJet_bound I hε hR hs hs1 A k m hY x)

/-- The bound is linear in the coefficient norm; the constant and strip width
are independent of the particular solved coefficient vector. -/
theorem complexProfile_bound I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
    k {Y} (hY : |Y| ≤ R) {z} (hz : |z.im| ≤ ε * (1 - s) / 2) :
    ‖complexProfile I ε A k Y z‖ ≤ (2 * jetConstant R s k) * ‖A‖ := by
  unfold complexProfile
  simpa only [mul_assoc] using (fun {c : ℕ → ℝ → ℝ} {C a : ℝ}
      (hC : 0 ≤ C) (ha : 0 < a) {z : ℂ} (hz : |z.im| ≤ a / 2)
      (hA : ∀ m, ‖c m z.re‖ ≤ C * (a⁻¹) ^ m) ↦ show ‖verticalExtension c z‖ ≤ 2 * C by
      have hb := tsum_of_norm_bounded ((hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left C) (verticalTerm_bound hC ha hz hA)
      norm_num at hb
      simpa only [verticalExtension, mul_comm C 2] using hb)
    (mul_nonneg (jetConstant_nonneg hR hs hs1 k) (norm_nonneg A))
    (mul_pos hε (by linarith)) hz
    (normalizedJet_bound I hε hR hs hs1 A k · hY z.re)

/-- Radial differentiation commutes with the constructed complex extension. -/
theorem complexProfile_hasDerivAt_Y I {ε R s} (hε : 0 < ε)
    (hR : 1 ≤ R) (hs : R / 20 < s) (hs1 : s < 1) A
    k {Y} (hY : |Y| < R) {z}
    (hz : z ∈ parameterStrip I (ε * (1 - s))) :
    HasDerivAt (complexProfile I ε A k · z)
      (complexProfile I ε A (k + 1) Y z) Y := by
  have ha : 0 < ε * (1 - s) := mul_pos hε (by linarith)
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun m y => verticalTerm (normalizedJet I ε A k y) m z)
    (g' := fun m y => verticalTerm (normalizedJet I ε A (k + 1) y) m z)
    ((summable_geometric_of_norm_lt_one
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left (jetConstant R s (k + 1) * ‖A‖)) isOpen_Ioo isPreconnected_Ioo
    (fun m y hy => (fun I {ε : ℝ} (hε : 0 < ε)
      A (k m : ℕ) {Y : ℝ} {z : ℂ}
      (hY : |Y| < 20) (hz : z.re ∈ Ioo I.left I.right) ↦ show HasDerivAt (fun y => verticalTerm (normalizedJet I ε A k y) m z)
        (verticalTerm (normalizedJet I ε A (k + 1) Y) m z) Y by
        simpa only [verticalTerm] using
          ((normalizedJet_hasDerivAt_Y I hε A k m hY hz).ofReal_comp).mul_const
            (((z.im : ℂ) * Complex.I) ^ m)) I hε A k m ((abs_lt.2 hy).trans (show R < 20 by linarith)) hz.1)
    (fun m y hy => verticalTerm_bound (mul_nonneg (jetConstant_nonneg hR hs hs1 (k + 1)) (norm_nonneg A) : 0 ≤ jetConstant R s (k + 1) * ‖A‖) ha hz.2.le
      (normalizedJet_bound I hε hR hs hs1 A (k + 1) · (abs_lt.2 hy).le z.re) m)
    (abs_lt.1 hY)
    (summable_verticalTerm
      (mul_nonneg (jetConstant_nonneg hR hs hs1 k) (norm_nonneg A)) ha hz.2.le
      (normalizedJet_bound I hε hR hs hs1 A k · hY.le z.re))
    (abs_lt.1 hY)

/-- The open complex tube around a closed real window. -/
noncomputable def parameterTube (J : Window) (δ : ℝ) : Set ℂ :=
  {z | ∃ x ∈ J.interval, dist z (x : ℂ) < δ}

theorem parameterTube_contains_real J {δ} (hδ : 0 < δ)
    {x : ℝ} (hx : x ∈ J.interval) : (x : ℂ) ∈ parameterTube J δ :=
  ⟨x, hx, by simpa using hδ⟩

/-- Strict containment of real windows supplies a positive complex tube in the
strip. Its width does not depend on any coefficient vector or derivative order. -/
theorem exists_parameterTube_subset I J (hleft : I.left < J.left)
    (hright : J.right < I.right) {a} (ha : 0 < a) :
    ∃ δ, 0 < δ ∧ parameterTube J δ ⊆ parameterStrip I a := by
  let δ := min (a / 4) (min ((J.left - I.left) / 2) ((I.right - J.right) / 2))
  have hδa : δ ≤ a / 4 := min_le_left _ _
  have hδl : δ ≤ (J.left - I.left) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ (I.right - J.right) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, (lt_min (by positivity) (lt_min (by linarith) (by linarith)) : 0 < δ), ?_⟩
  rintro z ⟨x, hx, hz⟩
  have him : |z.im| ≤ dist z (x : ℂ) := by
    simpa only [dist_eq_norm, sub_im, ofReal_im, sub_zero] using
      abs_im_le_norm (z - (x : ℂ))
  have hx' : J.left ≤ x ∧ x ≤ J.right := hx
  have hz' := abs_le.1 (show |z.re - x| ≤ dist z (x : ℂ) by
      simpa only [dist_eq_norm, sub_re, ofReal_re] using
        abs_re_le_norm (z - (x : ℂ)))
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end NavierStokes.AxisHolomorphic
