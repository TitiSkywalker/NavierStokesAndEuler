module

public import NavierStokes.ParametricKernelBounds
public import NavierStokes.FlatPrimitiveFactor
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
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
public import Init.Tactics
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Joint dependence of terminal flat primitive factors

The coefficient depends on a finite-dimensional auxiliary parameter and the
edge coordinate. The factor is the actual transformed improper integral.
-/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace NavierStokes.ParametricFlatFactor
open scoped ContDiff

section PartialJets

variable {P Y Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Actual iterated partial derivatives retain local joint smoothness.
The proof uses the derivative recursion, not independently supplied jets. -/
theorem contDiffAt_partial_iteratedFDeriv (F : P → Y → Z) n p y
    (hF : ContDiffAt ℝ ∞ (Function.uncurry F) (p, y)) :
    ContDiffAt ℝ ∞ (fun z : P × Y => iteratedFDeriv ℝ n (F z.1) z.2) (p, y) := by
  induction n with
  | zero =>
      simp [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact hF.continuousLinearMap_comp
          ((continuousMultilinearCurryFin0 ℝ Y Z).symm : Z →L[ℝ] Y [×0]→L[ℝ] Z)
  | succ n ih =>
      simp [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact ((ih.comp ((p, y), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd) : ContDiffAt ℝ ∞
          (fun q => iteratedFDeriv ℝ n (F q.1.1) q.2)
          ((p, y), y)).fderiv contDiffAt_snd (by simp) : ContDiffAt ℝ ∞
          (fun z => fderiv ℝ (iteratedFDeriv ℝ n (F z.1)) z.2) (p, y)).continuousLinearMap_comp
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Y) Z).symm :
            (Y →L[ℝ] Y [×n]→L[ℝ] Z) →L[ℝ] Y [×(n + 1)]→L[ℝ] Z)

end PartialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def kernel (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-c * t) *
    (FlatPrimitiveFactor.denominator y.2 t ^ j /
      FlatPrimitiveFactor.denominator y.2 t ^ 3) *
    b (y.1, FlatPrimitiveFactor.coordinate y.2 t)

def factor (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel c j b y t

def primitive (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) : ℝ :=
  FlatPrimitive.primitive c j (fun u => b (y.1, u)) y.2

theorem coefficient_slice_contDiff {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) p :
    ContDiff ℝ ∞ (fun u => b (p, u)) :=
  hb.comp (contDiff_const.prodMk contDiff_id)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem primitive_eq_scale_mul_factor c j b
    (y : E × ℝ) :
    primitive c j b y = FlatPrimitive.scale c j y.2 * factor c j b y := by
  by_cases hx : y.2 ≤ 0
  · simp [primitive, FlatPrimitive.primitive_of_nonpos c j _ hx,
      FlatPrimitive.scale, FlatCutoff.edge_of_nonpos c hx]
  · exact (fun p {x : ℝ} hx ↦ ((FlatPrimitiveFactor.primitive_eq_scale_mul_factor c j (fun u => b (p, u)) hx) : FlatPrimitive.primitive c j (fun u => b (p, u)) x =
   FlatPrimitive.scale c j x * factor c j b (p, x))) y.1 (lt_of_not_ge hx)

theorem kernel_joint_contDiffAt c j {b}
    (hb : ContDiff ℝ ∞ b) (y : E × ℝ) {t} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun q => kernel c j b q.2 q.1) (t, y) := by
  have hd : ContDiffAt ℝ ∞
      (fun q => FlatPrimitiveFactor.denominator q.2.2 q.1) (t, y) :=
    (contDiffAt_const.add ((contDiffAt_snd.snd.pow 2).mul contDiffAt_fst) : ContDiffAt ℝ ∞
      (fun q => 1 + q.2.2 ^ 2 * q.1) (t, y)).sqrt (FlatPrimitiveFactor.denominator_inner_pos y.2 ht.le).ne'
  exact ((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).exp : ContDiffAt ℝ ∞ (fun q => Real.exp (-c * q.1)) (t, y))).mul
    ((hd.pow j).div (hd.pow 3)
      (pow_ne_zero 3 (FlatPrimitiveFactor.denominator_pos y.2 ht.le).ne'))).mul (hb.contDiffAt.comp (t, y) (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.div hd (FlatPrimitiveFactor.denominator_pos y.2 ht.le).ne' : ContDiffAt ℝ ∞
          (fun q => FlatPrimitiveFactor.coordinate q.2.2 q.1) (t, y))) : ContDiffAt ℝ ∞
      (fun q => b (q.2.1, FlatPrimitiveFactor.coordinate q.2.2 q.1))
      (t, y))

theorem kernel_ae_contDiff c j {b : E × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ContDiff ℝ ∞ (fun y => kernel c j b y t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (fun c j {b : E × ℝ → ℝ}
      (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0 < t) ↦ show ContDiff ℝ ∞ (fun y => kernel c j b y t) by
      rw [contDiff_iff_contDiffAt]
      intro y
      exact (kernel_joint_contDiffAt c j hb y ht).comp y
        (contDiffAt_const.prodMk contDiffAt_id)) c j hb ht

/-- Joint smoothness gives measurability of every actual parameter derivative
in the integration variable. -/
theorem kernel_jet_continuousOn c j {b}
    (hb : ContDiff ℝ ∞ b) n (y : E × ℝ) :
    ContinuousOn (fun t => iteratedFDeriv ℝ n (kernel c j b · t) y) (Ioi 0) := by
  intro t ht
  exact ((contDiffAt_partial_iteratedFDeriv (fun t z => kernel c j b z t) n t y
      (kernel_joint_contDiffAt c j hb y ht)).comp t (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt

theorem kernel_jet_measurable c j {b}
    (hb : ContDiff ℝ ∞ b) n (y : E × ℝ) :
    AEStronglyMeasurable
      (fun t => iteratedFDeriv ℝ n (kernel c j b · t) y)
      (volume.restrict (Ioi 0)) :=
  (kernel_jet_continuousOn c j hb n y).aestronglyMeasurable measurableSet_Ioi

section FiniteParameters

variable [FiniteDimensional ℝ E]

/-- Uniform bounds for the coefficient jets on compact parameter sets,
together with the concrete joint kernel estimate, provide the integrable
majorants required for actual Fréchet differentiation under the integral. -/
theorem kernel_locallyDominated {c} (hc : 0 < c) j
    {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    SmoothParameterIntegral.LocallyDominated
      (kernel c j b) (volume.restrict (Ioi 0)) := by
  intro n y
  obtain ⟨B, hB, hD⟩ := (fun {b : E × ℝ → ℝ} hb
      R n ↦ show ∃ B, 0 ≤ B ∧ ∀ k ≤ n, ∀ z, ‖z‖ ≤ R →
        ‖iteratedFDeriv ℝ k b z‖ ≤ B by
      have hA (k : ℕ) : ∃ B, 0 ≤ B ∧ ∀ z, ‖z‖ ≤ R →
          ‖iteratedFDeriv ℝ k b z‖ ≤ B := by
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E × ℝ) R).exists_bound_of_continuousOn
          (hb.continuous_iteratedFDeriv
              (m := k) (le_of_lt (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)))).continuousOn
        refine ⟨max B 0, le_max_right _ _, ?_⟩
        intro z hz
        exact (hB z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans
          (le_max_left _ _)
      induction n with
      | zero =>
          obtain ⟨B, hB, hF⟩ := hA 0
          refine ⟨B, hB, ?_⟩
          intro k hk z hz
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst k
          exact hF z hz
      | succ n ih =>
          obtain ⟨B, hB, hE⟩ := ih
          obtain ⟨C, _hC, hG⟩ := hA (n + 1)
          refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
          intro k hk z hz
          rcases lt_or_eq_of_le hk with hlt | rfl
          · exact (hE k (Nat.le_of_lt_succ hlt) z hz).trans (le_max_left _ _)
          · exact (hG z hz).trans (le_max_right _ _)) hb (‖y‖ + 1) n
  obtain ⟨C, N, _hC, hC⟩ :=
    ParametricKernelBounds.kernel_iteratedFDeriv_bound_of_jetBounds hb c j n (show 0 ≤ ‖y‖ + 1 by positivity) hB hD
  refine ⟨1, by norm_num, (fun t => C * (1 + t) ^ N * Real.exp (-c * t)),
    FlatPrimitiveFactor.const_polynomial_exp_integrable hc C N, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro z hz
  have hH : ‖z - y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  exact hC z t (show ‖z‖ ≤ ‖y‖ + 1 by
      have hI : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - y) y
      linarith) ht.le

/-- The constructed normalized factor is jointly smooth in every auxiliary
parameter and the edge coordinate. -/
theorem factor_contDiff {c} (hc : 0 < c) j
    {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (factor c j b) :=
  SmoothParameterIntegral.contDiff_integral (kernel_ae_contDiff c j hb)
    (kernel_jet_measurable c j hb) (kernel_locallyDominated hc j hb)

end FiniteParameters

end NavierStokes.ParametricFlatFactor
