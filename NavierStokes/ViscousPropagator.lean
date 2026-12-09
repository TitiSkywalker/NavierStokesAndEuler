module

public import NavierStokes.PulseGrowth
public import NavierStokes.TangentODE
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
open Real

@[expose] public section

/-!
# Energy estimates for the viscous two-mode equation

The norm is the genuine Euclidean norm on `EuclideanSpace ℝ (Fin 2)`.
The auxiliary Hilbert-space lemmas derive an estimate from a differential
equation and an energy inequality; no propagator bound is assumed.
-/

namespace NavierStokes.ViscousPropagator

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The useful pulse bound: a positive envelope absorbs the variable reference
growth, while the remaining nonnegative error contributes one exponential. -/
theorem norm_le_envelope_mul_integral
    {a b} {u f} (A : ℝ → H →L[ℝ] H)
    (rate P : ℝ → ℝ) {μ} (hμ : 0 ≤ μ)
    (hPpos : ∀ t, 0 < P t) (hP : ∀ t, HasDerivAt P (rate t * P t) t)
    (hu : ContinuousOn u (Icc a b)) (hf : Continuous f)
    (hode : ∀ t ∈ Ico a b,
      HasDerivWithinAt u (A t (u t) + f t) (Ici t) t)
    (hA : ∀ t ∈ Ico a b, ∀ x,
      ⟪x, A t x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2) :
    ∀ t ∈ Icc a b,
      ‖u t‖ ≤ exp (μ * (t - a)) * P t *
        (‖u a‖ / P a + ∫ s in a..t, ‖f s‖ / P s) := by
  let W : ℝ → ℝ := fun t => P t * exp (μ * (t - a))
  have hC (t : ℝ) : 0 < W t := mul_pos (hPpos t) (exp_pos _)
  have hW (t : ℝ) : HasDerivAt W ((rate t + μ) * W t) t := by
    convert! (hP t).mul ((fun t ↦ show HasDerivAt (fun s => exp (μ * (s - a)))
      (μ * exp (μ * (t - a))) t by
        convert! (((hasDerivAt_id t).sub_const a).const_mul μ).exp using 1
        simp [id, mul_one]
        ring) t) using 1
    dsimp [W]
    ring
  intro t ht
  have h := ((fun {a b : ℝ} {u f : ℝ → H} A
        (growth W : ℝ → ℝ) (hC : ∀ t, 0 < W t)
        (hW : ∀ t, HasDerivAt W (growth t * W t) t)
        (hu : ContinuousOn u (Icc a b)) (hf : Continuous f)
        (hode : ∀ t ∈ Ico a b,
          HasDerivWithinAt u (A t (u t) + f t) (Ici t) t)
        (hA : ∀ t ∈ Ico a b, ∀ x : H,
          ⟪x, A t x⟫_ℝ ≤ growth t * ‖x‖ ^ 2) ↦ show ∀ t ∈ Icc a b,
          ‖u t‖ / W t ≤ ‖u a‖ / W a + ∫ s in a..t, ‖f s‖ / W s by
        have hE (t : ℝ) : HasDerivAt (fun s => (W s)⁻¹)
            (-growth t * (W t)⁻¹) t := by
          convert! (hW t).inv (ne_of_gt (hC t)) using 1
          field_simp [ne_of_gt (hC t)]
        have hD : Continuous (fun t => (W t)⁻¹) :=
          continuous_iff_continuousAt.2 fun t => (hE t).continuousAt
        let v : ℝ → H := fun t => (W t)⁻¹ • u t
        let F : ℝ → H := fun t => (W t)⁻¹ • f t
        let B : ℝ → H →L[ℝ] H := fun t => A t - growth t • ContinuousLinearMap.id ℝ H
        have hB (t : ℝ) (ht : t ∈ Ico a b) (x : H) : ⟪x, B t x⟫_ℝ ≤ 0 := by grind [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hn (t : ℝ) (x : H) : ‖(W t)⁻¹ • x‖ = ‖x‖ / W t := by
          rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.2 (hC t)),
            div_eq_mul_inv, mul_comm]
        have h := (fun {a b : ℝ} {u f : ℝ → H} A
            (hu : ContinuousOn u (Icc a b)) (hf : Continuous f)
            (hode : ∀ t ∈ Ico a b,
              HasDerivWithinAt u (A t (u t) + f t) (Ici t) t)
            (hA : ∀ t ∈ Ico a b, ∀ x : H, ⟪x, A t x⟫_ℝ ≤ 0) ↦ show ∀ t ∈ Icc a b, ‖u t‖ ≤ ‖u a‖ + ∫ s in a..t, ‖f s‖ by
            let B : ℝ → ℝ := fun t => ‖u a‖ + ∫ s in a..t, ‖f s‖
            have hB (t : ℝ) : HasDerivAt B ‖f t‖ t :=
              (intervalIntegral.integral_hasDerivAt_right (hf.norm.intervalIntegrable a t)
                (hf.norm.stronglyMeasurableAtFilter _ _) hf.norm.continuousAt).const_add ‖u a‖
            apply image_le_of_liminf_slope_right_le_deriv_boundary
              (continuous_norm.comp_continuousOn hu) (by simp [B])
              (fun t _ => (hB t).continuousAt.continuousWithinAt)
              (fun t _ => (hB t).hasDerivWithinAt)
            intro t ht r hr
            by_cases hz : u t = 0
            · have hd : HasDerivWithinAt u (f t) (Ici t) t := by
                simpa [hz] using hode t ht
              exact hd.liminf_right_slope_norm_le hr
            · have hn : 0 < ‖u t‖ := norm_pos_iff.2 hz
              exact ((fun {u : ℝ → H} {u' : H} {s : Set ℝ} {t : ℝ}
                hu (hne : u t ≠ 0) ↦ show HasDerivWithinAt (‖u ·‖) (⟪u t, u'⟫_ℝ / ‖u t‖) s t by
                  simpa [sqrt_sq_eq_abs, abs_norm, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
                    using (hu.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hne : ‖u t‖ ≠ 0)))) (hode t ht) hz).liminf_right_slope_le
                (lt_of_le_of_lt (show ⟪u t, A t (u t) + f t⟫_ℝ / ‖u t‖ ≤ ‖f t‖ by
                    apply (div_le_iff₀ hn).2
                    simpa [mul_comm] using (show ⟪u t, A t (u t) + f t⟫_ℝ ≤ ‖u t‖ * ‖f t‖ by
                        rw [inner_add_right]
                        exact (add_le_add (hA t ht (u t)) (real_inner_le_norm (u t) (f t))).trans_eq
                          (zero_add _))) hr)) B (hD.continuousOn.smul hu : ContinuousOn v (Icc a b)) (hD.smul hf : Continuous F) (fun t ht ↦ show HasDerivWithinAt v (B t (v t) + F t) (Ici t) t by
                    convert! (hE t).hasDerivWithinAt.smul (hode t ht) using 1
                    dsimp [v, F, B]
                    simp [sub_apply, smul_apply,
                      ContinuousLinearMap.id_apply, map_smul]
                    module) hB
        dsimp [v, F] at h
        simpa [hn] using h) A (rate · + μ) W
      hC hW hu hf hode hA) t ht
  rw [(show W a = P a by simp [W])] at h
  calc
    ‖u t‖ ≤ (‖u a‖ / P a + ∫ s in a..t, ‖f s‖ / P s) * W t :=
      (div_le_iff₀ (hC t)).1 (h.trans (add_le_add_right (show (∫ s in a..t, ‖f s‖ / W s) ≤ ∫ s in a..t, ‖f s‖ / P s by
          apply intervalIntegral.integral_mono_on ht.1
            ((hf.norm.div (continuous_iff_continuousAt.2 fun t => (hW t).continuousAt : Continuous W) (fun t => ne_of_gt (hC t))).intervalIntegrable a t) ((hf.norm.div (continuous_iff_continuousAt.2 fun t => (hP t).continuousAt : Continuous P) (fun t => ne_of_gt (hPpos t))).intervalIntegrable a t)
          intro s hs
          have he : 1 ≤ exp (μ * (s - a)) :=
            one_le_exp_iff.2 (mul_nonneg hμ (sub_nonneg.2 hs.1))
          exact div_le_div_of_nonneg_left (norm_nonneg _) (hPpos s) (show P s ≤ W s by
              dsimp [W]
              nlinarith [hPpos s])) _) : ‖u t‖ / W t ≤ ‖u a‖ / P a + ∫ s in a..t, ‖f s‖ / P s)
    _ = exp (μ * (t - a)) * P t *
        (‖u a‖ / P a + ∫ s in a..t, ‖f s‖ / P s) := by
      dsimp [W]
      ring

/-- Interval-only forcing version. Clamping the source outside the interval
shows that no global extension hypothesis on the forcing is needed. -/
theorem norm_le_envelope_mul_integral_on
    {a b} {u f} (A : ℝ → H →L[ℝ] H)
    (rate P : ℝ → ℝ) {μ} (hμ : 0 ≤ μ)
    (hPpos : ∀ t, 0 < P t) (hP : ∀ t, HasDerivAt P (rate t * P t) t)
    (hu : ContinuousOn u (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hode : ∀ t ∈ Ico a b,
      HasDerivWithinAt u (A t (u t) + f t) (Ici t) t)
    (hA : ∀ t ∈ Ico a b, ∀ x,
      ⟪x, A t x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2) :
    ∀ t ∈ Icc a b,
      ‖u t‖ ≤ exp (μ * (t - a)) * P t *
        (‖u a‖ / P a + ∫ s in a..t, ‖f s‖ / P s) := by
  by_cases hab : a ≤ b
  · let F : ℝ → H := fun s => f (projIcc a b hab s)
    have hF : Continuous F := hf.domRestrict.comp continuous_projIcc
    have hB (s : ℝ) (hs : s ∈ Icc a b) : F s = f s := by
      simp [F, projIcc_of_mem hab hs]
    intro t ht
    have heq : (∫ s in a..t, ‖F s‖ / P s) = ∫ s in a..t, ‖f s‖ / P s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      change ‖F s‖ / P s = ‖f s‖ / P s
      rw [hB s ⟨hs.1, hs.2.trans ht.2⟩]
    simpa [heq] using (norm_le_envelope_mul_integral A rate P hμ hPpos hP hu hF (fun s hs ↦ show HasDerivWithinAt u (A s (u s) + F s) (Ici s) s by
        rw [hB s (Ico_subset_Icc_self hs)]
        exact hode s hs) hA) t ht
  · intro t ht
    exact False.elim (hab (ht.1.trans ht.2))

/-- The two real modal coordinates with their Euclidean, not product-sup, norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Reflection in the growing coordinate. -/
noncomputable def reflection : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => !₂[x 0, -x 1]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp }

/-- `diag(lam,-lam)` as a genuine continuous linear operator. -/
noncomputable def diagonal (lam : ℝ) : Plane →L[ℝ] Plane := lam • reflection

/-- The actual diagonalized coefficient, including scalar damping and error. -/
noncomputable def coefficient (lam damping : ℝ) (E : Plane →L[ℝ] Plane) :
    Plane →L[ℝ] Plane :=
  diagonal lam - damping • ContinuousLinearMap.id ℝ Plane + E

theorem plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem diagonal_energy_le {lam} (hlam : 0 ≤ lam) x :
    ⟪x, diagonal lam x⟫_ℝ ≤ lam * ‖x‖ ^ 2 := by
  rw [(fun lam x ↦ show ⟪x, diagonal lam x⟫_ℝ = lam * ((x 0) ^ 2 - (x 1) ^ 2) by
      simp [diagonal, reflection, PiLp.inner_apply, Fin.sum_univ_two, pow_two]
      ring), plane_norm_sq]
  linarith [mul_nonneg hlam (sq_nonneg (x 1))]

/-- Operator norm controls its quadratic form without losing the sign of damping. -/
theorem error_energy_le (E : H →L[ℝ] H) x :
    ⟪x, E x⟫_ℝ ≤ ‖E‖ * ‖x‖ ^ 2 := by
  calc
    ⟪x, E x⟫_ℝ ≤ ‖x‖ * ‖E x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖E‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (E.le_opNorm x) (norm_nonneg x)
    _ = ‖E‖ * ‖x‖ ^ 2 := by ring

/-- Energy bound for the actual two-mode coefficient. -/
theorem coefficient_energy_le {lam} (hlam : 0 ≤ lam)
    damping E x :
    ⟪x, coefficient lam damping E x⟫_ℝ ≤ (lam - damping + ‖E‖) * ‖x‖ ^ 2 := by grind [coefficient, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, diagonal_energy_le, error_energy_le]

/-- The exponential-integral envelope has the required scalar ODE exactly. -/
theorem hasDerivAt_envelope {rate} (hrate : Continuous rate)
    midpoint t :
    HasDerivAt (GaussianEnvelope.envelope rate midpoint)
      (rate t * GaussianEnvelope.envelope rate midpoint t) t := by
  unfold GaussianEnvelope.envelope
  simpa [mul_comm] using ((intervalIntegral.integral_hasDerivAt_right
      (hrate.intervalIntegrable midpoint t) (hrate.stronglyMeasurableAtFilter _ _)
      hrate.continuousAt).exp)

/-- A nonzero integer harmonic only increases nonnegative fundamental damping. -/
theorem high_harmonic_damping {j : ℤ} (hj : j ≠ 0) {D d δ}
    (hD : 0 ≤ D) (hd : d - δ ≤ D) : d - δ ≤ (j : ℝ) ^ 2 * D := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast (show (1 : ℤ) ≤ j ^ 2 by
      have := sq_pos_of_ne_zero hj
      omega)
  exact hd.trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hjR hD)

/-- The positive reference eigenvalue appearing in the Gaussian construction. -/
noncomputable def referenceEigenvalue (lam u ell t : ℝ) : ℝ :=
  lam / sqrt (1 + (PulseGrowth.slotMagnitude u ell t) ^ 2)

/-- The fundamental damping fixed by the manuscript's choice of `B_s`. -/
noncomputable def referenceViscosity (lam u ell t : ℝ) : ℝ :=
  lam * (1 + (PulseGrowth.slotMagnitude u ell t) ^ 2) /
    ((1 + u ^ 2) * sqrt (1 + u ^ 2))

theorem referenceEigenvalue_nonneg {lam} (hlam : 0 ≤ lam) u ell t :
    0 ≤ referenceEigenvalue lam u ell t :=
  div_nonneg hlam (sqrt_nonneg _)

theorem continuous_referenceRate lam u ell :
    Continuous (GaussianEnvelope.referenceRate lam u ell) := continuous_iff_continuousAt.2 fun t =>
    (GaussianEnvelope.hasDerivAt_referenceRate lam u ell t).continuousAt

end NavierStokes.ViscousPropagator
