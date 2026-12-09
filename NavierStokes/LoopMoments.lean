module

public import Aesop.BuiltinRules
public import Batteries.Logic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Simps
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.MonotoneContinuity
open Real

@[expose] public section

/-!
# Exact moment algebra for the true-cone loop construction

This file proves the finite-distribution form of the averaging and rephasing
identities in Lemma 6.1 of the candidate manuscript. The formulas are algebraic;
no existence, smoothness, or invertibility of a circle reparametrization is
asserted here. The hypotheses of `rephased_moments` are ordinary mass, mean,
and variance constraints, not an assumption that a desired loop exists.

The final lemmas give explicit two-point distributions with prescribed variance.
They establish finite moment feasibility, including a one-sided support bound.
-/

namespace NavierStokes.LoopMoments

open scoped BigOperators

noncomputable section

variable {ι : Type*}

/-- The rephasing density relative to the old averaging parameter. -/
def phaseDensity (a v t : ℝ) : ℝ := a * (1 + t ^ 2) / v

/-- The positive first component of the loop shear. -/
def loopA (v t : ℝ) : ℝ := v / (1 + t ^ 2)

/-- The signed second component; this corresponds to `-b_L`. -/
def loopC (v t : ℝ) : ℝ := v * t / (1 + t ^ 2)

theorem one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by
  linarith [sq_nonneg t]

theorem loopA_pos v t (hv : 0 < v) : 0 < loopA v t := div_pos hv (one_add_sq_pos t)

theorem phaseDensity_pos a v t (ha : 0 < a) (hv : 0 < v) :
    0 < phaseDensity a v t := div_pos (mul_pos ha (one_add_sq_pos t)) hv

theorem loop_speed v t : loopA v t * (1 + t ^ 2) = v := by
  unfold loopA
  exact div_mul_cancel₀ v (ne_of_gt (one_add_sq_pos t))

theorem loop_slope v t (hv : v ≠ 0) : loopC v t / loopA v t = t := by
  unfold loopC loopA
  field_simp

/-- A two-point probability law. This is a concrete finite object, without
any hypothesis asserting the existence of the manuscript's smooth loop. -/
structure TwoPoint where
  leftWeight : ℝ
  rightWeight : ℝ
  leftValue : ℝ
  rightValue : ℝ

end

end NavierStokes.LoopMoments

end

-- merged from NavierStokes/SmoothLoop.lean
section
@[expose] public section

/-!
# Smooth periodic tilt functions and their actual integral moments

This file advances the finite moment calculations in `LoopMoments` to genuine
smooth functions on the real line, with period `2π` and actual interval
integrals. The cosine construction realizes all nonnegative variances. A
separate, explicit amplitude bound is required to preserve the stress
projection. Smoothness in parameters is stated using the amplitude, avoiding
an incorrect claim of smoothness of the square root at zero variance.

The positive exponential tilt used by the manuscript is also treated below.
Neither a smooth variance-inversion theorem nor a full true-cone result is
assumed or asserted.
-/

namespace NavierStokes.SmoothLoop

noncomputable section

open MeasureTheory
open scoped Interval ContDiff

/-- Angular average over one full turn. -/
def angularMean (f : ℝ → ℝ) : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)

theorem period_ne_zero : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt two_pi_pos

theorem angularMean_const c : angularMean (fun _ => c) = c := by simp [angularMean, intervalIntegral.integral_const, sub_zero, smul_eq_mul, period_ne_zero]

theorem angularMean_add f g (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun θ => f θ + g θ) = angularMean f + angularMean g := by
  unfold angularMean
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

theorem angularMean_sub f g (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun θ => f θ - g θ) = angularMean f - angularMean g := by
  unfold angularMean
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

theorem angularMean_const_mul c f :
    angularMean (c * f ·) = c * angularMean f := by
  unfold angularMean
  rw [intervalIntegral.integral_const_mul]
  ring

theorem angularMean_div_const f c :
    angularMean (f · / c) = angularMean f / c := by
  simp [div_eq_mul_inv, mul_comm _ c⁻¹, angularMean_const_mul]

theorem angularMean_cos : angularMean cos = 0 := by
  simp [angularMean]

theorem angularMean_cos_sq : angularMean (Real.cos · ^ 2) = 1 / 2 := by grind [angularMean, integral_cos_sq, sin_two_pi, sin_zero, mul_zero, sub_zero, zero_add, pi_ne_zero]

/-- A smooth tilt parametrized by its mean and its (signed) amplitude. -/
def cosineTilt (m amplitude θ : ℝ) : ℝ := m + amplitude * cos θ

/-- Variance expansion for actual angular integrals. -/
theorem angular_variance_identity t m
    (ht : Continuous t) (hmean : angularMean t = m) :
    angularMean (fun θ => (t θ - m) ^ 2) = angularMean (t · ^ 2) - m ^ 2 := by
  rw [(show (fun θ => (t θ - m) ^ 2) =
      (fun θ => (t θ ^ 2 - (2 * m) * t θ) + m ^ 2) by
      funext θ
      ring), angularMean_add _ _ ((ht.fun_pow 2).fun_sub (continuous_const.fun_mul ht)) continuous_const,
    angularMean_sub _ _ (ht.fun_pow 2) (continuous_const.fun_mul ht), angularMean_const_mul,
    angularMean_const, hmean]
  ring

open LoopMoments in
theorem angular_rephasing_moments t a m ρ v
    (ha : a ≠ 0) (hv : v ≠ 0) (ht : Continuous t) (hmean : angularMean t = m)
    (hvar : angularMean (fun θ => (t θ - m) ^ 2) = ρ / a)
    (hspeed : v = a * (1 + m ^ 2) + ρ) :
    angularMean (fun θ => phaseDensity a v (t θ)) = 1 ∧
      angularMean (fun θ => phaseDensity a v (t θ) * loopA v (t θ)) = a ∧
      angularMean (fun θ => phaseDensity a v (t θ) * loopC v (t θ)) = a * m := by
  constructor
  · have he := (fun t (a m ρ : ℝ) (ha : a ≠ 0)
      (ht : Continuous t) (hmean : angularMean t = m)
      (hvar : angularMean (fun θ => (t θ - m) ^ 2) = ρ / a) ↦ show a * angularMean (1 + t · ^ 2) = a * (1 + m ^ 2) + ρ by
      have hv := angular_variance_identity t m ht hmean
      rw [angularMean_add _ _ continuous_const (ht.fun_pow 2), angularMean_const, (show angularMean (t · ^ 2) = m ^ 2 + ρ / a by linarith)]
      field_simp; ring) t a m ρ ha ht hmean hvar
    rw [← hspeed] at he
    simp [phaseDensity, angularMean_div_const, angularMean_const_mul, he, div_self hv]
  constructor
  · simp_rw [(fun (a v t : ℝ) (hv : v ≠ 0) ↦ show phaseDensity a v t * loopA v t = a by
      unfold phaseDensity loopA
      field_simp) a v _ hv]
    exact angularMean_const a
  · simp_rw [(fun (a v t : ℝ) (hv : v ≠ 0) ↦ show phaseDensity a v t * loopC v t = a * t by
      unfold phaseDensity loopC
      field_simp) a v _ hv]
    rw [angularMean_const_mul, hmean]

open LoopMoments in
theorem smooth_loop_shears (t : ℝ → ℝ) v
    (ht : ContDiff ℝ (∞ : WithTop ℕ∞) t) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun θ => loopA v (t θ)) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun θ => loopC v (t θ)) := by
  have hA : ContDiff ℝ (∞ : WithTop ℕ∞) (1 + t · ^ 2) :=
    contDiff_const.add (ht.pow 2)
  have hnz : ∀ θ, 1 + t θ ^ 2 ≠ 0 := fun θ => ne_of_gt (one_add_sq_pos (t θ))
  exact ⟨contDiff_const.div hA hnz, (contDiff_const.mul ht).div hA hnz⟩

open LoopMoments in
theorem periodic_loop_shears t v
    (ht : Function.Periodic t (2 * Real.pi)) :
    Function.Periodic (fun θ => loopA v (t θ)) (2 * Real.pi) ∧
      Function.Periodic (fun θ => loopC v (t θ)) (2 * Real.pi) := by aesop

/-- The normalizing angular mean in the manuscript's exponential family,
using cosine instead of sine (a translation of the angular origin). -/
def expNormalizer (s : ℝ) : ℝ := angularMean (fun θ => exp (s * cos θ))

theorem expNormalizer_pos s : 0 < expNormalizer s := by
  apply (fun f (hf : Continuous f) (hA : ∀ θ, 0 < f θ) ↦ show 0 < angularMean f by
      exact div_pos (intervalIntegral.intervalIntegral_pos_of_pos
        (hf.intervalIntegrable _ _) hA two_pi_pos) two_pi_pos)
  · exact continuous_exp.comp (continuous_const.fun_mul continuous_cos)
  · intro θ
    exact exp_pos _

theorem expNormalizer_zero : expNormalizer 0 = 1 := by simp [expNormalizer, zero_mul, exp_zero, angularMean_const]

def normalizedExp (s θ : ℝ) : ℝ := exp (s * cos θ) / expNormalizer s

theorem normalizedExp_contDiff s :
    ContDiff ℝ (∞ : WithTop ℕ∞) (normalizedExp s) := (contDiff_exp.comp (contDiff_const.mul contDiff_cos)).div_const _

theorem normalizedExp_mean s : angularMean (normalizedExp s) = 1 := by
  unfold normalizedExp
  rw [angularMean_div_const]
  exact div_self (ne_of_gt (expNormalizer_pos s))

/-- The divided exponential tilt. Its smooth extension at `p=0` is handled
separately below; this expression by itself is not that extension. -/
def expTilt (m d μ p θ : ℝ) : ℝ := m + (d / p) * (normalizedExp (μ * p) θ - 1)

theorem expTilt_variance m d μ p :
    angularMean (fun θ => (expTilt m d μ p θ - m) ^ 2) =
      (d / p) ^ 2 * (expNormalizer (2 * (μ * p)) / expNormalizer (μ * p) ^ 2 - 1) := by
  rw [(show (fun θ => (expTilt m d μ p θ - m) ^ 2) =
      fun θ => (d / p) ^ 2 * (normalizedExp (μ * p) θ - 1) ^ 2 by
      funext θ
      dsimp [expTilt]
      ring), angularMean_const_mul, (fun s ↦ show angularMean (fun θ => (normalizedExp s θ - 1) ^ 2) =
        expNormalizer (2 * s) / expNormalizer s ^ 2 - 1 by
      rw [angular_variance_identity _ 1 (normalizedExp_contDiff s).continuous (normalizedExp_mean s),
        (fun s ↦ show angularMean (normalizedExp s · ^ 2) =
            expNormalizer (2 * s) / expNormalizer s ^ 2 by
            rw [(show (normalizedExp s · ^ 2) =
                (fun θ => exp ((2 * s) * cos θ) / expNormalizer s ^ 2) by
                funext θ
                dsimp [normalizedExp]
                rw [div_pow, show (2 * s) * cos θ = s * cos θ + s * cos θ by ring,
                  exp_add, pow_two]), angularMean_div_const]
            rfl)]
      norm_num)]

/-- Correct value at vanishing transverse stress. Smooth dependence across
`p=0` is a separate analytic obligation; only angular smoothness is proved. -/
def extendedExpTilt (m d μ p : ℝ) : ℝ → ℝ :=
  if p = 0 then cosineTilt m (d * μ) else expTilt m d μ p

attribute [local simp] extendedExpTilt

theorem extendedExpTilt_contDiff m d μ p :
    ContDiff ℝ (∞ : WithTop ℕ∞) (extendedExpTilt m d μ p) := by
  by_cases hp : p = 0
  have cosineTilt_contDiff (m amplitude : ℝ) :
      ContDiff ℝ (∞ : WithTop ℕ∞) (cosineTilt m amplitude) := contDiff_const.add (contDiff_const.mul contDiff_cos)
  · simp_all [ite_eq_left hp, ite_eq_left]
  have expTilt_contDiff (m d μ p : ℝ) :
      ContDiff ℝ (∞ : WithTop ℕ∞) (expTilt m d μ p) := contDiff_const.add (contDiff_const.mul ((normalizedExp_contDiff _).sub contDiff_const))
  · simp_all [ite_eq_right hp, ite_eq_right]

theorem extendedExpTilt_periodic m d μ p :
    Function.Periodic (extendedExpTilt m d μ p) (2 * Real.pi) := by
  by_cases hp : p = 0
  · simpa [extendedExpTilt, ite_eq_left hp] using (fun (m amplitude : ℝ) ↦ show Function.Periodic (cosineTilt m amplitude) (2 * Real.pi) by
      intro θ
      simp [cosineTilt, cos_periodic θ]) m (d * μ)
  · simpa [extendedExpTilt, ite_eq_right hp] using (fun (m d μ p : ℝ) ↦ show Function.Periodic (expTilt m d μ p) (2 * Real.pi) by
      intro θ
      simp [expTilt, (fun s ↦ show Function.Periodic (normalizedExp s) (2 * Real.pi) by
          intro θ
          simp [normalizedExp, cos_periodic θ]) (μ * p) θ]) m d μ p

theorem extendedExpTilt_mean m d μ p :
    angularMean (extendedExpTilt m d μ p) = m := by
  by_cases hp : p = 0
  · simpa [extendedExpTilt, ite_eq_left hp] using (fun (m amplitude : ℝ) ↦ show angularMean (cosineTilt m amplitude) = m by
      unfold cosineTilt
      rw [angularMean_add _ _ continuous_const (continuous_const.fun_mul continuous_cos),
        angularMean_const, angularMean_const_mul, angularMean_cos]
      ring) m (d * μ)
  · simpa [extendedExpTilt, ite_eq_right hp] using (fun (m d μ p : ℝ) ↦ show angularMean (expTilt m d μ p) = m by
      unfold expTilt
      rw [angularMean_add _ _ continuous_const
          (continuous_const.fun_mul ((normalizedExp_contDiff _).continuous.fun_sub continuous_const)),
        angularMean_const, angularMean_const_mul,
        angularMean_sub _ _ (normalizedExp_contDiff _).continuous continuous_const,
        normalizedExp_mean, angularMean_const]
      ring) m d μ p

theorem extendedExpTilt_variance_zero m d μ :
    angularMean (fun θ => (extendedExpTilt m d μ 0 θ - m) ^ 2) = d ^ 2 * μ ^ 2 / 2 := by simp [mul_pow, angularMean_const_mul, angularMean_cos_sq, cosineTilt]; grind [extendedExpTilt, mul_pow, angularMean_const_mul, angularMean_cos_sq, cosineTilt]

theorem extendedExpTilt_projection_positive p₁ p₂ m d μ
    (hd : 0 < d) (hmargin : 2 ≤ p₁ + p₂ * m - d) :
    ∀ θ, 2 < p₁ + p₂ * extendedExpTilt m d μ p₂ θ := by
  intro θ
  by_cases hp : p₂ = 0
  · simp [hp, zero_mul] at hmargin ⊢
    linarith
  · simp [extendedExpTilt, ite_eq_right hp]
    exact lt_of_le_of_lt hmargin ((fun (p₁ p₂ m d μ : ℝ) (hp : p₂ ≠ 0) (hd : 0 < d) ↦ show ∀ θ, p₁ + p₂ * m - d < p₁ + p₂ * expTilt m d μ p₂ θ by
        intro θ
        rw [(fun (p₁ p₂ m d μ θ : ℝ) (hp : p₂ ≠ 0) ↦ show p₁ + p₂ * expTilt m d μ p₂ θ =
              (p₁ + p₂ * m - d) + d * normalizedExp (μ * p₂) θ by
            unfold expTilt
            field_simp; ring) p₁ p₂ m d μ θ hp]
        exact lt_add_of_pos_right _ (mul_pos hd ((fun (s θ : ℝ) ↦ (div_pos (exp_pos _) (expNormalizer_pos s) : 0 < normalizedExp s θ)) _ _))) p₁ p₂ m d μ hp hd θ)

/-- A positive normalized density on a circle, given as a smooth periodic
function on its universal covering line. The construction `densityOfTilt`
below supplies these data from the already proved moment identity. -/
structure CircleDensity where
  rate : ℝ → ℝ
  smooth : ContDiff ℝ (∞ : WithTop ℕ∞) rate
  positive : ∀ θ, 0 < rate θ
  periodic : Function.Periodic rate (2 * Real.pi)
  integral_one : (∫ θ in (0 : ℝ)..(2 * Real.pi), rate θ) = 1

def phaseMap (d : CircleDensity) (θ : ℝ) : ℝ := ∫ x in (0 : ℝ)..θ, d.rate x

theorem phaseMap_hasDerivAt d θ :
    HasDerivAt (phaseMap d) (d.rate θ) θ := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact d.smooth.continuous.intervalIntegrable _ _
  · exact d.smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact d.smooth.continuous.continuousAt

theorem phaseMap_strictMono d : StrictMono (phaseMap d) :=
  strictMono_of_hasDerivAt_pos (phaseMap_hasDerivAt d) d.positive

theorem phaseMap_int_fullTurn d (n : ℤ) :
    phaseMap d ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) := by
  simpa [phaseMap, zero_add, d.integral_one, zsmul_eq_mul, mul_one] using (d.periodic.intervalIntegral_add_zsmul_eq n 0
      (fun a b => d.smooth.continuous.intervalIntegrable a b))

theorem phaseMap_surjective d : Function.Surjective (phaseMap d) := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt |y|
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨θ, _, heq⟩ :=
    intermediate_value_Icc (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt two_pi_pos) : -(n : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi)) ((show ContDiff ℝ (∞ : WithTop ℕ∞) (phaseMap d) by
        rw [contDiff_infty_iff_deriv]
        refine ⟨fun θ => (phaseMap_hasDerivAt d θ).differentiableAt, ?_⟩
        rw [(funext (fun θ => (phaseMap_hasDerivAt d θ).deriv) : deriv (phaseMap d) = d.rate)]
        exact d.smooth)).continuous.continuousOn (show y ∈ Set.Icc (phaseMap d (-(n : ℝ) * (2 * Real.pi)))
      (phaseMap d ((n : ℝ) * (2 * Real.pi))) by simpa only [(show phaseMap d (-(n : ℝ) * (2 * Real.pi)) = -(n : ℝ) by simpa only [Int.cast_neg, Int.cast_natCast] using phaseMap_int_fullTurn d (-(n : ℤ))), (show phaseMap d ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) by simpa only [Int.cast_natCast] using phaseMap_int_fullTurn d (n : ℤ)), Set.mem_Icc] using (show -(n : ℝ) ≤ y ∧ y ≤ (n : ℝ) by
          have h₁ := neg_abs_le y
          have h₂ := le_abs_self y
          constructor <;> linarith))
  exact ⟨θ, heq⟩

/-- The phase map is an actual global homeomorphism, not an assumed inverse. -/
def phaseHomeomorph (d : CircleDensity) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (phaseMap d) (phaseMap_strictMono d)
    (phaseMap_surjective d)).toHomeomorph

def rephase (d : CircleDensity) (f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  f ((phaseHomeomorph d).symm φ)

theorem rephase_periodic d f
    (hf : Function.Periodic f (2 * Real.pi)) : Function.Periodic (rephase d f) 1 := by
  intro φ
  dsimp [rephase]
  rw [(fun d φ ↦ show (phaseHomeomorph d).symm (φ + 1) = (phaseHomeomorph d).symm φ + 2 * Real.pi by
      apply (phaseHomeomorph d).injective
      have phaseHomeomorph_apply (d : CircleDensity) (θ : ℝ) :
          phaseHomeomorph d θ = phaseMap d θ := rfl
      rw [(phaseHomeomorph d).apply_symm_apply, phaseHomeomorph_apply, (fun d θ ↦ show phaseMap d (θ + 2 * Real.pi) = phaseMap d θ + 1 by
          simpa [phaseMap, zero_add, d.integral_one] using (d.periodic.intervalIntegral_add_eq_add 0 θ
              (fun a b => d.smooth.continuous.intervalIntegrable a b)))]
      change φ + 1 = phaseHomeomorph d ((phaseHomeomorph d).symm φ) + 1
      rw [(phaseHomeomorph d).apply_symm_apply])]
  exact hf _

/-- The actual change of variables for the constructed smooth inverse. -/
theorem integral_rephase d f (hf : Continuous f) :
    (∫ φ in (0 : ℝ)..1, rephase d f φ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * d.rate θ := by
  have phaseMap_fullTurn (d : CircleDensity) : phaseMap d (2 * Real.pi) = 1 := d.integral_one
  simpa [Function.comp_apply, (fun d f θ ↦ show rephase d f (phaseMap d θ) = f θ by
      change f ((phaseHomeomorph d).symm (phaseHomeomorph d θ)) = f θ
      rw [(phaseHomeomorph d).symm_apply_apply]), (fun d ↦ show phaseMap d 0 = 0 by simp [phaseMap]), phaseMap_fullTurn] using (intervalIntegral.integral_comp_mul_deriv
          (a := (0 : ℝ)) (b := 2 * Real.pi) (f := phaseMap d) (f' := d.rate)
          (g := rephase d f) (fun θ _ => phaseMap_hasDerivAt d θ)
          d.smooth.continuous.continuousOn (hf.comp (phaseHomeomorph d).symm.continuous)).symm

open LoopMoments in
def densityOfTilt (t : ℝ → ℝ) (a m ρ v : ℝ)
    (ha : 0 < a) (hv : 0 < v) (ht : ContDiff ℝ (∞ : WithTop ℕ∞) t)
    (hperiodic : Function.Periodic t (2 * Real.pi))
    (hmean : angularMean t = m)
    (hvar : angularMean (fun θ => (t θ - m) ^ 2) = ρ / a)
    (hspeed : v = a * (1 + m ^ 2) + ρ) : CircleDensity where
  rate θ := phaseDensity a v (t θ) / (2 * Real.pi)
  smooth := ((contDiff_const.mul (contDiff_const.add (ht.pow 2))).div_const v).div_const _
  positive θ := div_pos (phaseDensity_pos a v (t θ) ha hv) two_pi_pos
  periodic := by intro θ; dsimp; rw [hperiodic θ]
  integral_one := by
    rw [intervalIntegral.integral_div]
    exact (angular_rephasing_moments t a m ρ v (ne_of_gt ha) (ne_of_gt hv)
      ht.continuous hmean hvar hspeed).1

end

end NavierStokes.SmoothLoop

end
