module

public import NavierStokes.FlatKernelBounds
public import NavierStokes.SmoothParameterIntegral
public import NavierStokes.FlatPrimitive
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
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
public import Init.Tactics
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
open Real

@[expose] public section

/-!
# The transformed integral for a terminal flat primitive

The change of variables is `u = x / sqrt (1 + x² t)` for `x > 0`.
Natural powers of the square root encode the real power `(j - 3) / 2`
without truncating subtraction in the natural numbers.
-/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ContDiff
open NavierStokes.FlatCutoff NavierStokes.FlatPrimitive

namespace NavierStokes.FlatPrimitiveFactor
open scoped ContDiff

def denominator (x t : ℝ) : ℝ := sqrt (1 + x ^ 2 * t)

def coordinate (x t : ℝ) : ℝ := x / denominator x t

def kernel (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * exp (-c * t) *
    (denominator x t ^ j / denominator x t ^ 3) * b (coordinate x t)

def factor (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel c j b x t

theorem denominator_inner_pos x {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * t := by
  have := mul_nonneg (sq_nonneg x) ht
  linarith

theorem denominator_pos x {t} (ht : 0 ≤ t) : 0 < denominator x t := sqrt_pos.2 (denominator_inner_pos x ht)

theorem denominator_sq x {t} (ht : 0 ≤ t) :
    denominator x t ^ 2 = 1 + x ^ 2 * t :=
  sq_sqrt (denominator_inner_pos x ht).le

theorem coordinate_pos {x t} (hx : 0 < x) (ht : 0 ≤ t) : 0 < coordinate x t :=
  div_pos hx (denominator_pos x ht)

theorem coordinate_injOn {x} (hx : 0 < x) : InjOn (coordinate x) (Ioi 0) := by
  intro t ht s hs h
  have hsq := congrArg (fun a => a ^ 2) ((mul_left_cancel₀ hx.ne' ((div_eq_div_iff (denominator_pos x ht.le).ne'
      (denominator_pos x hs.le).ne').1 h)).symm : denominator x t = denominator x s)
  rw [denominator_sq x ht.le, denominator_sq x hs.le] at hsq
  exact mul_left_cancel₀ (pow_ne_zero 2 hx.ne') (by linarith : x ^ 2 * t = x ^ 2 * s)

theorem coordinate_image {x} (hx : 0 < x) : coordinate x '' Ioi 0 = Ioo 0 x := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (fun {x t : ℝ} (hx : 0 < x) (ht : 0 < t) ↦ show coordinate x t ∈ Ioo 0 x by
        have hd : 1 < denominator x t := by
          simpa [denominator, sqrt_one] using sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (show 1 < 1 + x ^ 2 * t by
              have := mul_pos (sq_pos_of_pos hx) ht
              linarith)
        constructor
        · exact coordinate_pos hx ht.le
        · apply (div_lt_iff₀ (denominator_pos x ht.le)).2
          nlinarith) hx ht
  · intro hu
    let t : ℝ := (x ^ 2 - u ^ 2) / (x ^ 2 * u ^ 2)
    refine ⟨t, (show 0 < t by
        apply div_pos
        · nlinarith [hu.1, hu.2]
        · exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hu.1)), ?_⟩
    rw [coordinate, (show denominator x t = x / u by rw [denominator, (show 1 + x ^ 2 * t = (x / u) ^ 2 by
        dsimp [t]
        field_simp [hx.ne', hu.1.ne'] ; ring), sqrt_sq (div_nonneg hx.le hu.1.le)])]
    field_simp

theorem edge_coordinate c {x t} (hx : 0 < x) (ht : 0 ≤ t) :
    edge c (coordinate x t) = edge c x * exp (-c * t) := by
  rw [edge_of_pos c (coordinate_pos hx ht), edge_of_pos c hx, ← exp_add]
  congr 1
  calc
    -c / coordinate x t ^ 2 = (-c / x ^ 2) * denominator x t ^ 2 := by
      dsimp [coordinate]
      field_simp
    _ = (-c / x ^ 2) * (1 + x ^ 2 * t) := by rw [denominator_sq x ht]
    _ = -c / x ^ 2 + -c * t := by field_simp ; ring

theorem transformed_integrand c j b
    {x t} (hx : 0 < x) (ht : 0 ≤ t) :
    |-(x ^ 3 / (2 * denominator x t ^ 3))| *
        integrand c j b (coordinate x t) =
      scale c j x * kernel c j b x t := by
  have hd : 0 < denominator x t := denominator_pos x ht
  rw [abs_neg, abs_of_pos (div_pos (pow_pos hx 3) (mul_pos (by norm_num) (pow_pos hd 3)))]
  simp [integrand, scale, kernel, edge_coordinate c hx ht]
  dsimp [coordinate]
  rw [div_pow]
  field_simp

/-- Exact change of variables for the actual primitive. The Jacobian theorem
supplies the equality even before separate integrability estimates are used. -/
theorem primitive_eq_scale_mul_factor c j b
    {x} (hx : 0 < x) :
    primitive c j b x = scale c j x * factor c j b x := by
  have hA := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => ((fun {t : ℝ} ht ↦ show HasDerivAt (coordinate x) (-(x ^ 3 / (2 * denominator x t ^ 3))) t by
        have hd : HasDerivAt (denominator x) (x ^ 2 / (2 * denominator x t)) t :=
          (show HasDerivAt (fun s => 1 + x ^ 2 * s) (x ^ 2) t by simpa using ((hasDerivAt_id t).const_mul (x ^ 2)).const_add 1).sqrt (denominator_inner_pos x ht).ne'
        convert! ((hasDerivAt_const t x).div hd (denominator_pos x ht).ne') using 1
        field_simp ; ring) ht.le).hasDerivWithinAt)
    (coordinate_injOn hx) (integrand c j b)
  rw [coordinate_image hx] at hA
  rw [primitive, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    hA]
  calc
    (∫ t in Ioi (0 : ℝ), |-(x ^ 3 / (2 * denominator x t ^ 3))| •
        integrand c j b (coordinate x t)) =
        ∫ t in Ioi (0 : ℝ), scale c j x * kernel c j b x t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact transformed_integrand c j b hx ht.le
    _ = scale c j x * factor c j b x := integral_const_mul _ _

/-- Every fixed polynomial majorant is integrable against the decaying
exponential on the transformed half-line. -/
theorem polynomial_exp_integrable {c} (hc : 0 < c) N :
    IntegrableOn (fun t => (1 + t) ^ N * exp (-c * t)) (Ioi 0) := by
  have hc2 : 0 < c / 2 := half_pos hc
  apply integrable_of_isBigO_exp_neg hc2 _ (Asymptotics.isLittleO_of_tendsto (fun t ht => (exp_ne_zero _ ht).elim) (show Tendsto
      (fun t => ((1 + t) ^ N * exp (-c * t)) / exp (-(c / 2) * t))
      atTop (𝓝 0) by
        have hh := (show Tendsto (fun t => (1 + t) ^ N * exp (-(c / 2) * (1 + t)))
      atTop (𝓝 0) by
            simpa [Function.comp_def, rpow_natCast] using
              (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) (c / 2) hc2).comp (show Tendsto (fun t => 1 + t) atTop atTop by
                  apply tendsto_atTop.2
                  intro r
                  filter_upwards [eventually_ge_atTop r] with t ht
                  linarith)).mul_const (exp (c / 2))
        simp [zero_mul] at hh
        convert! hh using 1
        funext t
        rw [mul_div_assoc, ← exp_sub, mul_assoc, ← exp_add]
        congr 2
        ring) : (fun t => (1 + t) ^ N * exp (-c * t)) =o[atTop]
      (fun t => exp (-(c / 2) * t))).isBigO
  exact (((continuous_const.add continuous_id).pow N).mul
    ((continuous_const.mul continuous_id).rexp)).continuousOn

theorem const_polynomial_exp_integrable {c} (hc : 0 < c) C N :
    IntegrableOn (fun t => C * (1 + t) ^ N * exp (-c * t)) (Ioi 0) := by
  simpa [IntegrableOn, mul_assoc] using (polynomial_exp_integrable hc N).const_mul C

theorem kernel_ae_contDiff c j {b} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ContDiff ℝ ∞ (kernel c j b · t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact FlatKernelBounds.kernel_contDiff_x hb c j ht.le

theorem kernel_iteratedDeriv_measurable c j {b}
    (hb : ContDiff ℝ ∞ b) n x :
    AEStronglyMeasurable (fun t => iteratedDeriv n (kernel c j b · t) x)
      (volume.restrict (Ioi 0)) := ((NavierStokes.FlatKernelBounds.kernel_iteratedDeriv_continuousOn_t hb c j n x).mono
      Ioi_subset_Ici_self : ContinuousOn
      (fun t => iteratedDeriv n (fun y => kernel c j b y t) x) (Ioi 0)).aestronglyMeasurable measurableSet_Ioi

/-- All hypotheses for dominated differentiation come from actual kernel
derivatives and polynomial-exponential bounds on bounded parameter sets. -/
theorem kernel_locallyDominated {c} (hc : 0 < c) j {b}
    (hb : ContDiff ℝ ∞ b) :
    SmoothParameterIntegral.LocallyDominatedDeriv
      (kernel c j b) (volume.restrict (Ioi 0)) := by
  intro n x
  obtain ⟨C, N, _hC, hA⟩ :=
    FlatKernelBounds.kernel_iteratedDeriv_bound hb c j n (by positivity : 0 ≤ |x| + 1)
  refine ⟨1, by norm_num, (fun t => C * (1 + t) ^ N * exp (-c * t)),
    const_polynomial_exp_integrable hc C N, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro y hy
  have hB : |y - x| < 1 := by simpa [Metric.mem_ball, dist_eq] using hy
  simpa [norm_eq_abs, kernel, FlatKernelBounds.kernel, coordinate, denominator, FlatKernelBounds.coordinate, FlatKernelBounds.denominator] using hA y t (show |y| ≤ |x| + 1 by
      have hC : |y| ≤ |y - x| + |x| := by
        simpa [sub_add_cancel] using abs_add_le (y - x) x
      linarith) ht.le

/-- The concrete transformed integral is smooth on all of `ℝ`, including
across the endpoint of the original primitive. -/
theorem factor_contDiff {c} (hc : 0 < c) j {b}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (factor c j b) :=
  SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv
    (kernel_ae_contDiff c j hb) (kernel_iteratedDeriv_measurable c j hb)
    (kernel_locallyDominated hc j hb)

end NavierStokes.FlatPrimitiveFactor
