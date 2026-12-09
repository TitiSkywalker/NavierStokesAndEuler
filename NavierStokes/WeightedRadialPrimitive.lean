module

public import NavierStokes.RadialAlias
public import NavierStokes.UniformCone
public import NavierStokes.WeightedClasses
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
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.GCongr
public import NavierStokes.FlatPrimitiveFactor
open Real

@[expose] public section

/-!
# Uniform flat-weight estimates for radial primitives

The initial coordinate is additive distance from the left endpoint of a fixed
interval `(0,L)`. The constants in the estimates are independent of the point
approaching either endpoint and of any auxiliary shifts in the source.
-/

noncomputable section

namespace NavierStokes.WeightedRadialPrimitive

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open FlatCutoff

theorem nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

def delta (L x : ℝ) : ℝ := min 1 (min x (L - x))
def zeta (cL cR L x : ℝ) : ℝ := edge cL x * edge cR (L - x)
def weight (cL cR L : ℝ) (m : ℕ) (x : ℝ) : ℝ := zeta cL cR L x / delta L x ^ m
def singleWeight (c : ℝ) (m : ℕ) (x : ℝ) : ℝ := edge c x / x ^ m

theorem delta_pos {L x} (hx : x ∈ Ioo 0 L) : 0 < delta L x := lt_min zero_lt_one (lt_min hx.1 (sub_pos.2 hx.2))

theorem delta_le_one L x : delta L x ≤ 1 := min_le_left _ _
theorem delta_le_left L x : delta L x ≤ x :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem delta_le_right L x : delta L x ≤ L - x :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem zeta_pos cL cR {L x} (hx : x ∈ Ioo 0 L) : 0 < zeta cL cR L x := mul_pos (edge_pos cL hx.1) (edge_pos cR (sub_pos.2 hx.2))

theorem zeta_continuous {cL cR} (hL : 0 < cL) (hR : 0 < cR) L :
    Continuous (zeta cL cR L) :=
  (edge_contDiff hL : ContDiff ℝ ∞ _).continuous.mul
    ((edge_contDiff hR : ContDiff ℝ ∞ _).continuous.comp (continuous_const.sub continuous_id))

theorem weight_pos cL cR m {L x} (hx : x ∈ Ioo 0 L) :
    0 < weight cL cR L m x := div_pos (zeta_pos cL cR hx) (pow_pos (delta_pos hx) m)

theorem zeta_le_weight cL cR m {L x} (hx : x ∈ Ioo 0 L) :
    zeta cL cR L x ≤ weight cL cR L m x := by
  apply (le_div_iff₀ (pow_pos (delta_pos hx) m)).2
  exact mul_le_of_le_one_right (zeta_pos cL cR hx).le
    (pow_le_one₀ (delta_pos hx).le (delta_le_one L x))

theorem edge_le_one {c} (hc : 0 ≤ c) x : edge c x ≤ 1 := by
  by_cases hx : x ≤ 0
  · rw [edge_of_nonpos c hx]
    exact zero_le_one
  · rw [edge_of_pos c (lt_of_not_ge hx)]
    exact exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc) (sq_nonneg x))

theorem singleWeight_nonneg c m x : 0 ≤ singleWeight c m x := by
  by_cases hx : x ≤ 0
  · simp [singleWeight, edge_of_nonpos c hx]
  · exact div_nonneg (edge_nonneg c x) (pow_nonneg (le_of_not_ge hx) m)

theorem singleWeight_continuous {c} (hc : 0 < c) m :
    Continuous (singleWeight c m) := (edge_div_pow_contDiff hc m : ContDiff ℝ ∞ _).continuous

/-- Compactness of the actual transformed improper integral gives one constant
for the primitive, uniformly down to the flat endpoint. -/
theorem single_primitive_uniform {c} (hc : 0 < c) m {R} (hR : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ x, 0 < x → x ≤ R →
      intervalIntegral (singleWeight c m) 0 x volume ≤ C * singleWeight c m x := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((FlatPrimitiveFactor.factor_contDiff hc m contDiff_const).continuous : Continuous (FlatPrimitiveFactor.factor c m (fun _ => 1))).continuousOn : ContinuousOn _ (Icc (0 : ℝ) R))
  let C := max C₀ 0
  refine ⟨C * R ^ 3, mul_nonneg (le_max_right _ _) (pow_nonneg hR.le _), ?_⟩
  intro x hx hxR
  rw [(show intervalIntegral (singleWeight c m) 0 x volume =
      (singleWeight c m x * x ^ 3) * FlatPrimitiveFactor.factor c m (fun _ => 1) x by
      unfold singleWeight
      simpa [FlatPrimitive.primitive, FlatPrimitive.integrand, FlatPrimitive.scale,
        mul_one] using
        FlatPrimitiveFactor.primitive_eq_scale_mul_factor c m (fun _ => 1) hx)]
  calc
    _ ≤ (singleWeight c m x * x ^ 3) * C :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hC₀ x ⟨hx.le, hxR⟩).trans (le_max_left _ _)) : FlatPrimitiveFactor.factor c m (fun _ => 1) x ≤ C)
        (mul_nonneg (singleWeight_nonneg c m x) (pow_nonneg hx.le _))
    _ ≤ (singleWeight c m x * R ^ 3) * C := by
      apply mul_le_mul_of_nonneg_right _ (show 0 ≤ C from le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxR 3) (singleWeight_nonneg c m x)
    _ = (C * R ^ 3) * singleWeight c m x := by ring

theorem delta_left_half {L x} (hx : x ≤ L / 2) : delta L x = min 1 x := by
  unfold delta
  rw [min_eq_left (by linarith : x ≤ L - x)]

/-- The two-edge weight on the left half is controlled by two integrable
single-edge weights. This includes all powers of the clipped edge distance. -/
theorem weight_le_left_majorant {cL cR L x} (hcR : 0 ≤ cR)
    m (hx : 0 < x) (hxL : x ≤ L / 2) :
    weight cL cR L m x ≤ singleWeight cL 0 x + singleWeight cL m x := by
  have he : edge cL x * edge cR (L - x) ≤ edge cL x :=
    mul_le_of_le_one_right (edge_nonneg cL x) (edge_le_one hcR _)
  unfold weight zeta
  rw [delta_left_half hxL]
  by_cases hx1 : x ≤ 1
  · rw [min_eq_right hx1]
    exact (div_le_div_of_nonneg_right he (pow_nonneg hx.le m)).trans
      (le_add_of_nonneg_left (singleWeight_nonneg cL 0 x))
  · rw [min_eq_left (le_of_not_ge hx1), one_pow, div_one]
    apply he.trans
    rw [(show singleWeight cL 0 x = edge cL x by simp [singleWeight])]
    exact le_add_of_nonneg_right (singleWeight_nonneg cL m x)

theorem weight_reflect cL cR L m x :
    weight cL cR L m (L - x) = weight cR cL L m x := by
  simp [weight, zeta, delta, sub_sub_cancel, mul_comm, min_comm (L - x) x]

/-- Dividing by the opposite-edge value at the midpoint is a fixed constant,
independent of the variable tending to the left endpoint. -/
theorem left_single_le_weight {cL cR L x} (hcR : 0 ≤ cR)
    m (hx : 0 < x) (hxL : x ≤ L / 2) :
    singleWeight cL m x ≤ (edge cR (L / 2))⁻¹ * weight cL cR L m x := by
  have hδ : 0 < delta L x := delta_pos (⟨hx, by linarith⟩ : x ∈ Ioo 0 L)
  refine (div_le_div_of_nonneg_left (edge_nonneg cL x) (pow_pos hδ m)
      (pow_le_pow_left₀ hδ.le (delta_le_left L x) m) : singleWeight cL m x ≤ edge cL x / delta L x ^ m).trans ?_
  calc
    edge cL x / delta L x ^ m ≤
        (edge cL x / delta L x ^ m) * (edge cR (L - x) / edge cR (L / 2)) :=
      le_mul_of_one_le_right (div_nonneg (edge_nonneg cL x) (pow_nonneg hδ.le m)) ((le_div_iff₀ (edge_pos cR (half_pos (show 0 < L by linarith)) : 0 < edge cR (L / 2))).2 (by simpa using ((fun {c : ℝ} hc ↦ show Monotone (edge c) by
          intro x y hxy
          by_cases hx : x ≤ 0
          · rw [edge_of_nonpos c hx]
            exact edge_nonneg c y
          · have hx0 : 0 < x := lt_of_not_ge hx
            rw [edge_of_pos c hx0, edge_of_pos c (lt_of_lt_of_le hx0 hxy : 0 < y)]
            apply exp_le_exp.2
            simpa [neg_div] using neg_le_neg (div_le_div_of_nonneg_left hc (sq_pos_of_pos hx0) (show x ^ 2 ≤ y ^ 2 by nlinarith))) hcR (by linarith) : edge cR (L / 2) ≤ edge cR (L - x))) : 1 ≤ edge cR (L - x) / edge cR (L / 2))
    _ = (edge cR (L / 2))⁻¹ * weight cL cR L m x := by
      unfold weight zeta
      ring

def wholeMajorant (cL cR L : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  singleWeight cL 0 x + singleWeight cL m x +
    (singleWeight cR 0 (L - x) + singleWeight cR m (L - x))

theorem weight_le_wholeMajorant {cL cR L x} (hcL : 0 ≤ cL) (hcR : 0 ≤ cR)
    m (hx : x ∈ Ioo 0 L) :
    weight cL cR L m x ≤ wholeMajorant cL cR L m x := by
  by_cases hh : x ≤ L / 2
  · exact (weight_le_left_majorant hcR m hx.1 hh).trans
      (le_add_of_nonneg_right (add_nonneg (singleWeight_nonneg cR 0 _)
        (singleWeight_nonneg cR m _)))
  · have hr := weight_le_left_majorant (cL := cR) hcL m (sub_pos.2 hx.2)
      (show L - x ≤ L / 2 by linarith)
    rw [weight_reflect] at hr
    exact hr.trans (le_add_of_nonneg_left
      (add_nonneg (singleWeight_nonneg cL 0 _) (singleWeight_nonneg cL m _)))

theorem wholeMajorant_continuous {cL cR} (hcL : 0 < cL) (hcR : 0 < cR)
    L m : Continuous (wholeMajorant cL cR L m) :=
  ((singleWeight_continuous hcL 0).add (singleWeight_continuous hcL m)).add
    (((singleWeight_continuous hcR 0).add (singleWeight_continuous hcR m)).comp
      (continuous_const.sub continuous_id))

/-- A single global bound for the weighted envelope on the whole finite shell. -/
theorem weight_uniform_bound {cL cR} (hcL : 0 < cL) (hcR : 0 < cR)
    L m :
    ∃ D, 0 ≤ D ∧ ∀ x ∈ Ioo (0 : ℝ) L, weight cL cR L m x ≤ D := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((wholeMajorant_continuous hcL hcR L m).continuousOn :
      ContinuousOn _ (Icc (0 : ℝ) L))
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (weight_le_wholeMajorant hcL.le hcR.le m hx).trans
    ((le_abs_self _).trans ((hD x ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)))

theorem middle_weight_lower_bound {cL cR L ρ}
    (hcL : 0 < cL) (hcR : 0 < cR) (hρ : 0 < ρ) :
    ∃ d, 0 < d ∧ ∀ m, ∀ x ∈ Icc ρ (L - ρ), d ≤ weight cL cR L m x := by
  obtain ⟨d, hd, hb⟩ := IsCompact.exists_forall_le' isCompact_Icc
    (zeta_continuous hcL hcR L).continuousOn
    (fun x (hx : x ∈ Icc ρ (L - ρ)) => zeta_pos cL cR
      (show x ∈ Ioo 0 L from ⟨lt_of_lt_of_le hρ hx.1, by linarith [hx.2]⟩))
  refine ⟨d, hd, ?_⟩
  intro m x hx
  exact (hb x hx).trans (zeta_le_weight cL cR m
    ⟨lt_of_lt_of_le hρ hx.1, by linarith [hx.2]⟩)

section Integrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The left inverse estimate is uniform at the endpoint, with no loss of
the polynomial edge exponent. It applies to arbitrary Banach-valued sources. -/
theorem left_primitive_uniform
    {cL cR L} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) m :
    ∃ K, 0 ≤ K ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x, 0 < x → x ≤ L / 2 →
        ‖intervalIntegral f 0 x volume‖ ≤ K * A * weight cL cR L m x := by
  obtain ⟨K₀, hK₀, hb₀⟩ := single_primitive_uniform hcL 0 (half_pos hL)
  obtain ⟨Kₘ, hKₘ, hbₘ⟩ := single_primitive_uniform hcL m (half_pos hL)
  let R := (edge cR (L / 2))⁻¹
  refine ⟨(K₀ + Kₘ) * R, mul_nonneg (add_nonneg hK₀ hKₘ) (inv_nonneg.2 (edge_nonneg _ _) : 0 ≤ R), ?_⟩
  intro f A hA hf x hx hxL
  let g : ℝ → ℝ := fun s => A * (singleWeight cL 0 s + singleWeight cL m s)
  have hi := intervalIntegral.norm_integral_le_abs_of_norm_le (show ∀ᵐ s ∂volume.restrict (uIoc 0 x), ‖f s‖ ≤ g s by
      rw [uIoc_of_le hx.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hf s ⟨hs.1, (show s < L by linarith [hs.2])⟩).trans (mul_le_mul_of_nonneg_left
        (weight_le_left_majorant hcR.le m hs.1 (hs.2.trans hxL)) hA)) ((continuous_const.mul ((singleWeight_continuous hcL 0).add (singleWeight_continuous hcL m)) : Continuous g).intervalIntegrable 0 x)
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hx.le (fun s => mul_nonneg hA
      (add_nonneg (singleWeight_nonneg cL 0 s) (singleWeight_nonneg cL m s)) : ∀ s, 0 ≤ g s))] at hi
  calc
    ‖intervalIntegral f 0 x volume‖ ≤ intervalIntegral g 0 x volume := hi
    _ = A * (intervalIntegral (singleWeight cL 0) 0 x volume +
        intervalIntegral (singleWeight cL m) 0 x volume) := by
      dsimp [g]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((singleWeight_continuous hcL 0).intervalIntegrable 0 x)
          ((singleWeight_continuous hcL m).intervalIntegrable 0 x)]
    _ ≤ A * (K₀ * singleWeight cL 0 x + Kₘ * singleWeight cL m x) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb₀ x hx hxL) (hbₘ x hx hxL)) hA
    _ ≤ A * (K₀ * (R * weight cL cR L m x) + Kₘ * (R * weight cL cR L m x)) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ((fun {cL cR L x : ℝ} (hcR : 0 ≤ cR)
      m (hx : 0 < x) (hxL : x ≤ L / 2) ↦ show singleWeight cL 0 x ≤ (edge cR (L / 2))⁻¹ * weight cL cR L m x by
            exact (left_single_le_weight (cL := cL) hcR 0 hx hxL).trans (mul_le_mul_of_nonneg_left (show weight cL cR L 0 x ≤ weight cL cR L m x by simpa [weight, pow_zero, div_one] using zeta_le_weight cL cR m (⟨hx, by linarith⟩ : x ∈ Ioo 0 L)) (inv_nonneg.2 (edge_nonneg _ _)))) hcR.le m hx hxL) hK₀)
          (mul_le_mul_of_nonneg_left (left_single_le_weight hcR.le m hx hxL) hKₘ)) hA
    _ = (K₀ + Kₘ) * R * A * weight cL cR L m x := by ring

/-- Reflection gives the corresponding endpoint-uniform right inverse bound. -/
theorem right_primitive_uniform
    {cL cR L} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) m :
    ∃ K, 0 ≤ K ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x, L / 2 ≤ x → x < L →
        ‖intervalIntegral f x L volume‖ ≤ K * A * weight cL cR L m x := by
  obtain ⟨K, hK, hb⟩ := left_primitive_uniform (V := V) hcR hcL hL m
  refine ⟨K, hK, ?_⟩
  intro f A hA hf x hxL hx
  simpa [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero,
    weight_reflect] using (hb (fun s => f (L - s)) A hA (show ∀ s ∈ Ioo (0 : ℝ) L,
        ‖f (L - s)‖ ≤ A * weight cR cL L m s by
        intro s hs
        simpa [weight_reflect] using (hf (L - s) ⟨sub_pos.2 hs.2, by linarith [hs.1]⟩)) (L - x) (sub_pos.2 hx) (by linarith))

end Integrals

/-! ### Pullback to logarithmic edge distances on a fixed positive annulus -/

def logLength (a b : ℝ) : ℝ := log (b / a)
def logPosition (a X : ℝ) : ℝ := log (X / a)
def logWeight (cL cR a b : ℝ) (m : ℕ) (X : ℝ) : ℝ :=
  weight cL cR (logLength a b) m (logPosition a X)

theorem logLength_pos {a b} (ha : 0 < a) (hab : a < b) : 0 < logLength a b :=
  log_pos ((one_lt_div ha).2 hab)

theorem logPosition_mem {a b X} (ha : 0 < a) (hX : X ∈ Ioo a b) :
    logPosition a X ∈ Ioo 0 (logLength a b) := ⟨Real.log_pos ((one_lt_div ha).2 hX.1),
    Real.log_lt_log (div_pos (lt_trans ha hX.1) ha) (div_lt_div_of_pos_right hX.2 ha)⟩

def expCoordinate (a s : ℝ) : ℝ := a * exp s

theorem expCoordinate_logPosition {a X} (ha : 0 < a) (hX : 0 < X) :
    expCoordinate a (logPosition a X) = X := by
  unfold expCoordinate logPosition
  rw [exp_log (div_pos hX ha)]
  field_simp

section LogIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def expPullback (a : ℝ) (f : ℝ → V) (s : ℝ) : V :=
  expCoordinate a s • f (expCoordinate a s)

/-- Actual change of variables, including the radial integration Jacobian. -/
theorem expPullback_integral a (f : ℝ → V) (hf : Continuous f) l r :
    intervalIntegral (expPullback a f) l r volume =
      intervalIntegral f (expCoordinate a l) (expCoordinate a r) volume := intervalIntegral.integral_deriv_smul_comp (fun s _ => (Real.hasDerivAt_exp s).const_mul a : ∀ s ∈ uIcc l r, HasDerivAt (expCoordinate a) (expCoordinate a s) s)
    (continuous_const.mul Real.continuous_exp).continuousOn hf

theorem expPullback_bound {a b cL cR A} (ha : 0 < a) (hab : a < b)
    m (f : ℝ → V) (_hA : 0 ≤ A)
    (hf : ∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) :
    ∀ s ∈ Ioo 0 (logLength a b),
      ‖expPullback a f s‖ ≤ (b * A) * weight cL cR (logLength a b) m s := by
  intro s hs
  have hX := (fun {a b s : ℝ} (ha : 0 < a) (hab : a < b)
      (hs : s ∈ Ioo 0 (logLength a b)) ↦ show expCoordinate a s ∈ Ioo a b by
      have hlo : 1 < exp s := one_lt_exp_iff.2 hs.1
      constructor <;> unfold expCoordinate
      · nlinarith
      · simpa [mul_comm] using ((lt_div_iff₀ ha).1 (show exp s < b / a by
                simpa [logLength, exp_log (div_pos (lt_trans ha hab) ha)] using (exp_lt_exp.2 hs.2)))) ha hab hs
  unfold expPullback
  rw [norm_smul, norm_eq_abs, abs_of_pos (lt_trans ha hX.1)]
  have h := mul_le_mul hX.2.le (hf _ hX) (norm_nonneg _) (lt_trans ha hab).le
  simpa [logWeight, (fun {a : ℝ} ha s ↦ show logPosition a (expCoordinate a s) = s by
      unfold logPosition expCoordinate
      rw [(show a * exp s / a = exp s by field_simp), log_exp]) ha s, mul_assoc] using h

/-- Left logarithmic-edge estimate in the original positive radial variable.
The extra constant is only the fixed upper radial endpoint b. -/
theorem log_left_primitive_uniform
    {a b cL cR} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) m :
    ∃ K, 0 ≤ K ∧ ∀ (f : ℝ → V), Continuous f → ∀ A, 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ X ∈ Ioo a b, logPosition a X ≤ logLength a b / 2 →
        ‖intervalIntegral f a X volume‖ ≤ K * A * logWeight cL cR a b m X := by
  obtain ⟨K, hK, hB⟩ := left_primitive_uniform (V := V) hcL hcR (logLength_pos ha hab) m
  refine ⟨K * b, mul_nonneg hK (lt_trans ha hab).le, ?_⟩
  intro f hfc A hA hf X hX hC
  have hx := logPosition_mem ha hX
  have h := hB (expPullback a f) (b * A) (mul_nonneg (lt_trans ha hab).le hA)
    (expPullback_bound ha hab m f hA hf) (logPosition a X) hx.1 hC
  rw [expPullback_integral a f hfc,
    expCoordinate_logPosition ha (lt_trans ha hX.1)] at h
  simpa [expCoordinate, exp_zero, mul_one, logWeight, mul_assoc] using h

/-- Right logarithmic-edge estimate in the original positive radial variable. -/
theorem log_right_primitive_uniform
    {a b cL cR} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) m :
    ∃ K, 0 ≤ K ∧ ∀ (f : ℝ → V), Continuous f → ∀ A, 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ X ∈ Ioo a b, logLength a b / 2 ≤ logPosition a X →
        ‖intervalIntegral f X b volume‖ ≤ K * A * logWeight cL cR a b m X := by
  obtain ⟨K, hK, hB⟩ := right_primitive_uniform (V := V) hcL hcR (logLength_pos ha hab) m
  refine ⟨K * b, mul_nonneg hK (lt_trans ha hab).le, ?_⟩
  intro f hfc A hA hf X hX hC
  have h := hB (expPullback a f) (b * A) (mul_nonneg (lt_trans ha hab).le hA)
    (expPullback_bound ha hab m f hA hf) (logPosition a X) hC (logPosition_mem ha hX).2
  have hD : expCoordinate a (logLength a b) = b := expCoordinate_logPosition ha (lt_trans ha hab)
  rw [expPullback_integral a f hfc, expCoordinate_logPosition ha (lt_trans ha hX.1), hD] at h
  simpa [logWeight, mul_assoc] using h

/-- The entire weighted source has uniformly bounded mass on the positive
annulus. This also bounds every interior subinterval. -/
theorem log_interval_primitive_uniform
    {a b cL cR} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) m :
    ∃ D, 0 ≤ D ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ l r, a ≤ l → l ≤ r → r ≤ b →
        ‖intervalIntegral f l r volume‖ ≤ D * A := by
  obtain ⟨D, hD, hB⟩ := weight_uniform_bound hcL hcR (logLength a b) m
  refine ⟨D * (b - a), mul_nonneg hD (sub_pos.2 hab).le, ?_⟩
  intro f A hA hf l r hal hlr hrb
  rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
  have hi := norm_setIntegral_le_of_norm_le_const
    (by simp [volume_Ioo, ENNReal.ofReal_lt_top] : volume (Ioo l r) < ⊤) (show ∀ X ∈ Ioo l r, ‖f X‖ ≤ A * D by
        intro X hX
        have hXi : X ∈ Ioo a b := ⟨hal.trans_lt hX.1, hX.2.trans_le hrb⟩
        exact (hf X hXi).trans
          (mul_le_mul_of_nonneg_left (hB _ (logPosition_mem ha hXi)) hA))
  rw [volume_real_Ioo_of_le hlr] at hi
  calc
    _ ≤ (A * D) * (r - l) := hi
    _ ≤ (A * D) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hD)
    _ = (D * (b - a)) * A := by ring

end LogIntegrals

/-! ### Physical cutoffs and auxiliary shifts -/

section PhysicalIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Any fixed pair of interior physical plateau thresholds gives positive
logarithmic collars. This derives the collars from the endpoints. -/
theorem exists_log_plateau_width
    {a b c d} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (χ : ℝ → ℝ) (hleft : ∀ X, X ≤ c → χ X = 0)
    (hright : ∀ X, d ≤ X → χ X = 1) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ logLength a b / 2 ∧
      (∀ s, s ≤ ρ → χ (expCoordinate a s) = 0) ∧
      (∀ s, logLength a b - ρ ≤ s → χ (expCoordinate a s) = 1) := by
  let ρ := min (logPosition a c) (min (logLength a b - logPosition a d) (logLength a b / 2))
  have hρd : ρ ≤ logLength a b - logPosition a d :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ρ, (lt_min (logPosition_mem ha (show c ∈ Ioo a b from ⟨hac, hcd.trans hdb⟩)).1 (lt_min (sub_pos.2 (logPosition_mem ha (show d ∈ Ioo a b from ⟨hac.trans hcd, hdb⟩)).2) (half_pos (logLength_pos ha (hac.trans (hcd.trans hdb) : a < b)))) : 0 < ρ), ((min_le_right _ _).trans (min_le_right _ _) : ρ ≤ logLength a b / 2), ?_, ?_⟩ <;> intro s hs
  · apply hleft
    calc
      expCoordinate a s ≤ expCoordinate a (logPosition a c) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (hs.trans (min_le_left _ _ : ρ ≤ logPosition a c))) ha.le
      _ = c := expCoordinate_logPosition ha (ha.trans hac)
  · apply hright
    calc
      d = expCoordinate a (logPosition a d) := (expCoordinate_logPosition ha (ha.trans (hac.trans hcd))).symm
      _ ≤ expCoordinate a s :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) ha.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A source slice along the actual affine shifted radial characteristic. -/
def radialSlice (M : ℝ) (v : E) (f : ℝ × E → V) (z : ℝ × E) (s : ℝ) : V :=
  f (s, z.2 + (M * (s - z.1)) • v)

omit [NormedSpace ℝ V] in
theorem radialSlice_continuous {f : ℝ × E → V} (hf : Continuous f)
    M v z : Continuous (radialSlice M v f z) := hf.comp (continuous_id.prodMk
    (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)))

end PhysicalIntegrals

/-! ### The actual transport operator -/

section Transport

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The uncorrected past primitive obeys the left weighted estimate uniformly
in every auxiliary shift. -/
theorem transport_past_left_uniform
    {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) m :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z, z.1 ∈ Ioo a b → logPosition a z.1 ≤ logLength a b / 2 →
        ‖TransportPrimitive.pastIntegral M v f z‖ ≤ K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hb⟩ := log_left_primitive_uniform (V := V) ha hab hcL hcR m
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA hB z hz hC
  rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs]
  exact hb (radialSlice M v f z) (radialSlice_continuous hf M v z) A hA
    (fun X hX => hB X hX _) z.1 hz hC

/-- The future primitive obeys the right weighted estimate. -/
theorem transport_future_right_uniform
    {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) m :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z, z.1 ∈ Ioo a b → logLength a b / 2 ≤ logPosition a z.1 →
        ‖TransportPrimitive.futureIntegral M v f z‖ ≤ K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hb⟩ := log_right_primitive_uniform (V := V) ha hab hcL hcR m
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA hB z hz hC
  rw [TransportPrimitive.futureIntegral_eq_radialInterval hf hs]
  exact hb (radialSlice M v f z) (radialSlice_continuous hf M v z) A hA
    (fun X hX => hB X hX _) z.1 hz hC

/-- A common bound for past and total mass, uniform in every shift and in the
point in the annulus. It is used only on a compact interior collar. -/
theorem transport_mass_uniform
    {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) m :
    ∃ D, 0 ≤ D ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z, z.1 ∈ Ioo a b →
        ‖TransportPrimitive.pastIntegral M v f z‖ ≤ D * A ∧
        ‖TransportPrimitive.totalIntegral M v f z‖ ≤ D * A := by
  obtain ⟨D, hD, hb⟩ := log_interval_primitive_uniform (V := V) ha hab hcL hcR m
  refine ⟨D, hD, ?_⟩
  intro M v f hf hs A hA hC z hz
  have hB : ∀ X ∈ Ioo a b,
      ‖radialSlice M v f z X‖ ≤ A * logWeight cL cR a b m X := fun X hX => hC X hX _
  rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs,
    TransportPrimitive.totalIntegral_eq_radialInterval hf hs]
  exact ⟨hb _ A hA hB a z.1 le_rfl hz.1.le hz.2.le,
    hb _ A hA hB a b le_rfl hab.le le_rfl⟩

/-- A smooth scalar radial cutoff has bounded actual Fréchet jets on the
entire strip, including its unbounded auxiliary directions. -/
theorem cutoff_finiteJet_bound a b (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) m :
    ∃ B, 0 ≤ B ∧ ∀ j, j ≤ m → ∀ z, z.1 ∈ Icc a b →
      ‖iteratedFDeriv ℝ j (fun y : ℝ × E => χ y.1) z‖ ≤ B := by
  choose C hC hb using (show ∀ j : Fin (m + 1), ∃ C, 0 ≤ C ∧
      ∀ x ∈ Icc a b, ‖iteratedFDeriv ℝ (j : ℕ) χ x‖ ≤ C by
      intro j
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hχ.continuous_iteratedFDeriv (m := (j : ℕ)) (nat_le_smooth j)).continuousOn :
          ContinuousOn (iteratedFDeriv ℝ (j : ℕ) χ) (Icc a b))
      exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩)
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro j hj z hz
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hA := (ContinuousLinearMap.fst ℝ ℝ E).iteratedFDeriv_comp_right hχ z
    (i := j) (nat_le_smooth j)
  change iteratedFDeriv ℝ j (fun y => χ y.1) z = _ at hA
  rw [hA]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j χ z.1‖ *
        ∏ _, ‖ContinuousLinearMap.fst ℝ ℝ E‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j χ z.1‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _)
    _ = ‖iteratedFDeriv ℝ j χ z.1‖ := mul_one _
    _ ≤ C j' := hb j' z.1 hz
    _ ≤ ∑ k, C k := (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ j') : C j' ≤ ∑ k, C k)

theorem iteratedFDeriv_eq_of_eventuallyEq
    {f g : ℝ × E → V} {z} (h : f =ᶠ[𝓝 z] g) j :
    iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j g z := by
  simpa [iteratedFDerivWithin_univ] using (show f =ᶠ[𝓝[univ] z] g by simpa [nhdsWithin_univ] using h).iteratedFDerivWithin_eq h.self_of_nhds j

/-- On an open left logarithmic collar, every actual derivative of the
compactified operator equals the corresponding derivative of the past integral. -/
theorem compact_jet_eq_past_on_left
    {a M ρ} {v} {f : ℝ × E → V} {χ}
    (ha : 0 < a) (hleft : ∀ s, s ≤ ρ → χ (expCoordinate a s) = 0)
    z (hz : 0 < z.1) (hzρ : logPosition a z.1 < ρ) j :
    iteratedFDeriv ℝ j (TransportPrimitive.compactIntegral χ M v f) z =
      iteratedFDeriv ℝ j (TransportPrimitive.pastIntegral M v f) z := by
  apply iteratedFDeriv_eq_of_eventuallyEq (j := j)
  filter_upwards [(continuous_fst.continuousAt.eventually (lt_mem_nhds hz) : ∀ᶠ y in 𝓝 z, 0 < y.1), ((((continuous_fst.div_const a).continuousAt : ContinuousAt (fun y => y.1 / a) z).log (div_ne_zero hz.ne' ha.ne') : ContinuousAt (fun y => logPosition a y.1) z).eventually (gt_mem_nhds hzρ) : ∀ᶠ y in 𝓝 z, logPosition a y.1 < ρ)] with y hyp hyl
  simp [TransportPrimitive.compactIntegral, (show χ y.1 = 0 by simpa [expCoordinate_logPosition ha hyp] using hleft (logPosition a y.1) hyl.le), zero_smul, sub_zero]

/-- On an open right logarithmic collar the compactified operator equals
the negative future integral, including all its actual derivatives. -/
theorem compact_jet_eq_neg_future_on_right
    {a b M ρ} {v} {f : ℝ × E → V} {χ}
    (ha : 0 < a) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hright : ∀ s, logLength a b - ρ ≤ s → χ (expCoordinate a s) = 1)
    z (hz : 0 < z.1) (hzρ : logLength a b - ρ < logPosition a z.1) j :
    iteratedFDeriv ℝ j (TransportPrimitive.compactIntegral χ M v f) z =
      -iteratedFDeriv ℝ j (TransportPrimitive.futureIntegral M v f) z := by
  rw [iteratedFDeriv_eq_of_eventuallyEq (show TransportPrimitive.compactIntegral χ M v f =ᶠ[𝓝 z]
      -TransportPrimitive.futureIntegral M v f by
      filter_upwards [(continuous_fst.continuousAt.eventually (lt_mem_nhds hz) : ∀ᶠ y in 𝓝 z, 0 < y.1), ((((continuous_fst.div_const a).continuousAt : ContinuousAt (fun y => y.1 / a) z).log (div_ne_zero hz.ne' ha.ne') : ContinuousAt (fun y => logPosition a y.1) z).eventually (lt_mem_nhds hzρ) : ∀ᶠ y in 𝓝 z, logLength a b - ρ < logPosition a y.1)] with y hyp hyr
      exact TransportPrimitive.compactIntegral_eq_neg_future hf hs y (show χ y.1 = 1 by simpa [expCoordinate_logPosition ha hyp] using hright (logPosition a y.1) hyr.le)) j, iteratedFDeriv_neg_apply]

variable [CompleteSpace V]

end Transport

/-! ### The manuscript's all-jet mean class on a concrete annulus -/

section LogStrip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A concrete `StripData`: the radial domain and both weights are explicit;
the only inputs beyond the annulus are the positive band scales. -/
noncomputable def logStripData (a b cL cR : ℝ) (ha : 0 < a)
    (hcL : 0 < cL) (hcR : 0 < cR) (ε S : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n) :
    WeightedClasses.StripData (ℝ × E) where
  domain := Prod.fst ⁻¹' Ioo a b
  isOpen_domain := isOpen_Ioo.preimage continuous_fst
  epsilon := ε
  epsilon_pos := hε
  epsilon_le_one := hεone
  slow := S
  one_le_slow := hS
  delta := fun z => delta (logLength a b) (logPosition a z.1)
  delta_pos := fun _ hz => delta_pos (logPosition_mem ha hz)
  zeta := fun z => zeta cL cR (logLength a b) (logPosition a z.1)
  zeta_smooth := by
    have hlog : ContDiffOn ℝ ∞ (fun z : ℝ × E => logPosition a z.1)
        (Prod.fst ⁻¹' Ioo a b) :=
      (contDiffOn_fst.div_const a).log (fun z hz => div_ne_zero (ha.trans hz.1).ne' ha.ne')
    exact ((edge_contDiff hcL : ContDiff ℝ ∞ _).comp_contDiffOn hlog).mul
      ((edge_contDiff hcR : ContDiff ℝ ∞ _).comp_contDiffOn (contDiffOn_const.sub hlog))
  zeta_nonneg := fun _ hz => (zeta_pos cL cR (logPosition_mem ha hz)).le

/-- On the concrete strip, the library majorant is exactly a band amplitude
times the explicit logarithmic radial weight. -/
theorem logStrip_majorant_eq
    {a b cL cR} ha hcL hcR
    ε S hε hεone hS
    α C p n (z : ℝ × E) (hz : z.1 ∈ Ioo a b) :
    WeightedClasses.majorant (logStripData a b cL cR ha hcL hcR ε S hε hεone hS)
      (fun _ y => (logStripData a b cL cR ha hcL hcR ε S hε hεone hS).zeta y) α C p n z =
      (C * (ε n) ^ α * (S n) ^ p) * logWeight cL cR a b p z.1 := by
  simp [WeightedClasses.majorant, WeightedClasses.StripData.growth, logStripData,
    max_eq_right ((one_le_inv₀ (delta_pos (logPosition_mem ha hz))).2 (delta_le_one _ _) : 1 ≤ (delta (logLength a b) (logPosition a z.1))⁻¹), mul_pow, logWeight, weight, div_eq_mul_inv]
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

end LogStrip

end NavierStokes.WeightedRadialPrimitive
