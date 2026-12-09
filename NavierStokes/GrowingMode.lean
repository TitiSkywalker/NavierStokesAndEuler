module

public import NavierStokes.PulseGrowth
public import NavierStokes.TangentODE
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Order.IntermediateValue
open Real

@[expose] public section

/-!
# The actual growing mode stays in a narrow cone

The invariant region is proved using a quadratic boundary function, without
dividing by the growing coordinate or assuming its positivity along the solution.
-/

namespace NavierStokes.GrowingMode

open Set Filter
open scoped Topology

abbrev State := EuclideanSpace ℝ (Fin 2)

/-- The actual two-mode coefficient, including four independent error entries. -/
noncomputable def modalOperator (lam damping e11 e12 e21 e22 : ℝ) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => !₂[(lam - damping + e11) * z 0 + e12 * z 1,
      e21 * z 0 + (-lam - damping + e22) * z 1]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp <;> ring }

@[simp] theorem modalOperator_zero lam damping e11 e12 e21 e22 z :
    modalOperator lam damping e11 e12 e21 e22 z 0 =
      (lam - damping + e11) * z 0 + e12 * z 1 := rfl

@[simp] theorem modalOperator_one lam damping e11 e12 e21 e22 z :
    modalOperator lam damping e11 e12 e21 e22 z 1 =
      e21 * z 0 + (-lam - damping + e22) * z 1 := rfl

/-- The inward algebra at the upper edge of the cone. -/
theorem upper_edge_factor_negative
    {lam lamMin eps r e11 e12 e21 e22 : ℝ}
    (hr : 0 < r) (hlam : lamMin ≤ lam)
    (he11 : |e11| ≤ eps) (he12 : |e12| ≤ eps)
    (he21 : |e21| ≤ eps) (he22 : |e22| ≤ eps)
    (hgap : eps * (1 + r) ^ 2 < 2 * lamMin * r) :
    e21 + r * (e22 - e11) - r ^ 2 * e12 - 2 * lam * r < 0 := by
  have hC : r * (e22 - e11) ≤ r * (2 * eps) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 he11).1, (abs_le.1 he22).2]) hr.le
  have hA : -(r ^ 2 * e12) ≤ r ^ 2 * eps := by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 he12).1 (sq_nonneg r)
    linarith
  have hB : lamMin * r ≤ lam * r := mul_le_mul_of_nonneg_right hlam hr.le
  linarith [(abs_le.1 he21).2]

/-- The inward algebra at the lower edge follows by reversing the off-diagonal signs. -/
theorem lower_edge_factor_negative
    {lam lamMin eps r e11 e12 e21 e22 : ℝ}
    (hr : 0 < r) (hlam : lamMin ≤ lam)
    (he11 : |e11| ≤ eps) (he12 : |e12| ≤ eps)
    (he21 : |e21| ≤ eps) (he22 : |e22| ≤ eps)
    (hgap : eps * (1 + r) ^ 2 < 2 * lamMin * r) :
    -e21 + r * (e22 - e11) + r ^ 2 * e12 - 2 * lam * r < 0 := by
  have h := upper_edge_factor_negative (e12 := -e12) (e21 := -e21)
    hr hlam he11 (by simpa [abs_neg] using he12)
    (by simpa [abs_neg] using he21) he22 hgap
  linarith

theorem hasDerivAt_coordinate {z} {z' : State} {t : ℝ}
    (hz : HasDerivAt z z' t) i :
    HasDerivAt (z · i) (z' i) t := (PiLp.proj 2 (fun _ => ℝ) i).hasFDerivAt.comp_hasDerivAt t hz

/-- A fixed constant for the manuscript's `O(1/S)` cone width. The added one
allows the same statement when the perturbation bound is zero. -/
noncomputable def coneConstant (lamMin C : ℝ) : ℝ := 4 * (C + 1) / lamMin

/-- An explicit sufficient meaning of "sufficiently large S". -/
theorem scaled_cone_conditions {lamMin C S}
    (hlamMin : 0 < lamMin) (hC : 0 ≤ C) (hS : 0 < S)
    (hlarge : 2 * coneConstant lamMin C ≤ S) :
    0 < coneConstant lamMin C / S ∧
      coneConstant lamMin C / S ≤ 1 / 2 ∧
      (C / S) * (1 + coneConstant lamMin C / S) ^ 2 <
        2 * lamMin * (coneConstant lamMin C / S) := by
  have hr : 0 < coneConstant lamMin C / S := div_pos (div_pos (mul_pos (by norm_num) (by linarith)) hlamMin : 0 < coneConstant lamMin C) hS
  have hA : coneConstant lamMin C / S ≤ 1 / 2 := by
    apply (div_le_iff₀ hS).2
    linarith
  have hE : (C / S) * (1 + coneConstant lamMin C / S) ^ 2 ≤ 4 * (C / S) := by
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left (by nlinarith : (1 + coneConstant lamMin C / S) ^ 2 ≤ 4) (div_nonneg hC hS.le)
  have hB : lamMin * (coneConstant lamMin C / S) = 4 * (C + 1) / S := by
    unfold coneConstant
    field_simp
  have hD : 4 * (C / S) < lamMin * (coneConstant lamMin C / S) := by
    rw [hB]
    have h := (div_lt_div_iff_of_pos_right hS).2 (show 4 * C < 4 * (C + 1) by linarith)
    convert! h using 1
    ring
  refine ⟨hr, hA, ?_⟩
  linarith [mul_pos hlamMin hr]

/-- Inside the proved cone, the growing coordinate has a multiplicative
derivative error. This is the only estimate used for its lower envelope. -/
theorem relative_error_of_cone
    {p q lam damping referenceDamping e11 e12 eps δ r : ℝ}
    (hp : 0 < p) (heps : 0 ≤ eps) (hcone : |q| ≤ r * p)
    (h11 : |e11| ≤ eps) (h12 : |e12| ≤ eps)
    (hd : |damping - referenceDamping| ≤ δ) :
    |(lam - damping + e11) * p + e12 * q - (lam - referenceDamping) * p| ≤
      (δ + eps * (1 + r)) * p := by
  have hd' : |referenceDamping - damping| ≤ δ := by
    simpa [abs_sub_comm] using hd
  have hB : |(referenceDamping - damping + e11) * p| ≤ (δ + eps) * p := by
    rw [abs_mul, abs_of_pos hp]
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact (abs_add_le _ _).trans (add_le_add hd' h11)
  have hA : |e12 * q| ≤ eps * (r * p) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right h12 (abs_nonneg q)).trans
      (mul_le_mul_of_nonneg_left hcone heps)
  calc
    |(lam - damping + e11) * p + e12 * q - (lam - referenceDamping) * p| =
        |(referenceDamping - damping + e11) * p + e12 * q| := by
      congr 1
      ring
    _ ≤ |(referenceDamping - damping + e11) * p| + |e12 * q| := abs_add_le _ _
    _ ≤ (δ + eps) * p + eps * (r * p) := add_le_add hB hA
    _ = (δ + eps * (1 + r)) * p := by ring

/-- Positivity, the `K/S` cone, and two-sided bounds by a supplied reference
envelope on a slot of length at most `L*S`. None of these conclusions is assumed.

For the manuscript normalization `z a 0 = P a`, the ratio of initial values is one.
The comparison constants are `exp(±(D+2*C)*L)`, independent of the scale `S`.
-/
theorem scaled_growing_mode_bounds
    {a b S C D L lamMin} (hab : a ≤ b)
    (hlamMin : 0 < lamMin) (hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 < S)
    (hlarge : 2 * coneConstant lamMin C ≤ S) (hslot : b - a ≤ L * S)
    (lam damping referenceDamping e11 e12 e21 e22 P : ℝ → ℝ) {z}
    (hA : ContinuousOn (fun t =>
      modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t)) (Icc a b))
    (hode : ∀ t ∈ Icc a b, HasDerivAt z
      (modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t) (z t)) t)
    (hlam : ∀ t ∈ Icc a b, lamMin ≤ lam t)
    (herr : ∀ t ∈ Icc a b,
      |e11 t| ≤ C / S ∧ |e12 t| ≤ C / S ∧ |e21 t| ≤ C / S ∧ |e22 t| ≤ C / S)
    (hdamping : ∀ t ∈ Icc a b, |damping t - referenceDamping t| ≤ D / S)
    (hPpos : ∀ t ∈ Icc a b, 0 < P t)
    (hP : ∀ t ∈ Icc a b, HasDerivAt P ((lam t - referenceDamping t) * P t) t)
    (hplus : 0 < z a 0) (hminus : z a 1 = 0) :
    ∀ t ∈ Icc a b,
      0 < z t 0 ∧ |z t 1| ≤ (coneConstant lamMin C / S) * z t 0 ∧
      exp (-(D + 2 * C) * L) * (z a 0 / P a) * P t ≤ z t 0 ∧
      z t 0 ≤ exp ((D + 2 * C) * L) * (z a 0 / P a) * P t := by
  have hF := (fun {a b S C lamMin : ℝ} (hab : a ≤ b)
      (hlamMin : 0 < lamMin) (hC : 0 ≤ C) (hS : 0 < S)
      (hlarge : 2 * coneConstant lamMin C ≤ S)
      (lam damping e11 e12 e21 e22 : ℝ → ℝ) {z : ℝ → State}
      (hA : ContinuousOn (fun t =>
        modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t)) (Icc a b))
      (hode : ∀ t ∈ Icc a b, HasDerivAt z
        (modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t) (z t)) t)
      (hlam : ∀ t ∈ Icc a b, lamMin ≤ lam t)
      (herr : ∀ t ∈ Icc a b,
        |e11 t| ≤ C / S ∧ |e12 t| ≤ C / S ∧ |e21 t| ≤ C / S ∧ |e22 t| ≤ C / S)
      (hplus : 0 < z a 0) (hminus : z a 1 = 0) ↦ show ∀ t ∈ Icc a b, 0 < z t 0 ∧ |z t 1| ≤ (coneConstant lamMin C / S) * z t 0 by
      obtain ⟨hr, _, hG⟩ := scaled_cone_conditions hlamMin hC hS hlarge
      exact (fun {a b r eps lamMin : ℝ} (hab : a ≤ b) (hr : 0 < r)
          (hG : eps * (1 + r) ^ 2 < 2 * lamMin * r)
          (lam damping e11 e12 e21 e22 : ℝ → ℝ) {z : ℝ → State}
          (hA : ContinuousOn (fun t =>
            modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t)) (Icc a b))
          (hode : ∀ t ∈ Icc a b, HasDerivAt z
            (modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t) (z t)) t)
          (hlam : ∀ t ∈ Icc a b, lamMin ≤ lam t)
          (herr : ∀ t ∈ Icc a b,
            |e11 t| ≤ eps ∧ |e12 t| ≤ eps ∧ |e21 t| ≤ eps ∧ |e22 t| ≤ eps)
          (hplus : 0 < z a 0) (hminus : z a 1 = 0) ↦ show ∀ t ∈ Icc a b, 0 < z t 0 ∧ |z t 1| ≤ r * z t 0 by
          have hM : z a ≠ 0 := by
            intro h
            have : z a 0 = 0 := by simp only [h, PiLp.zero_apply]
            linarith
          have hJ := (fun {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              {a b : ℝ} (hab : a ≤ b) (A : ℝ → H →L[ℝ] H)
              (hA : ContinuousOn A (Icc a b)) {z : ℝ → H}
              (hz : ∀ t ∈ Icc a b, HasDerivAt z (A t (z t)) t) (hM : z a ≠ 0) ↦ show ∀ t ∈ Icc a b, z t ≠ 0 by
              obtain ⟨L, hL⟩ := TangentODE.linear_uniform_lipschitz hab A (fun _ => (0 : H)) hA
              intro t ht hzt
              have hH : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
              exact hM ((show EqOn z (fun _ => (0 : H)) (Icc a t) by
                  apply ODE_solution_unique_of_mem_Icc_left
                    (v := fun s x => A s x) (s := fun _ => univ) (K := L)
                  · intro s hs
                    simpa only [add_zero] using (hL s (hH (Ioc_subset_Icc_self hs))).lipschitzOnWith
                  · exact fun s hs => (hz s (hH hs)).continuousAt.continuousWithinAt
                  · exact fun s hs => (hz s (hH (Ioc_subset_Icc_self hs))).hasDerivWithinAt
                  · exact fun _ _ => mem_univ _
                  · exact continuousOn_const
                  · intro s _
                    simpa only [map_zero] using (hasDerivAt_const s (0 : H)).hasDerivWithinAt
                  · exact fun _ _ => mem_univ _
                  · exact hzt) ⟨le_rfl, ht.1⟩)) hab _ hA hode hM
          have hp (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (z · 0)
              ((lam t - damping t + e11 t) * z t 0 + e12 t * z t 1) t :=
            hasDerivAt_coordinate (hode t ht) 0
          have hq (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (z · 1)
              (e21 t * z t 0 + (-lam t - damping t + e22 t) * z t 1) t :=
            hasDerivAt_coordinate (hode t ht) 1
          let barrier : ℝ → ℝ := fun t => (z t 1) ^ 2 - r ^ 2 * (z t 0) ^ 2
          let barrier' : ℝ → ℝ := fun t =>
            2 * z t 1 * (e21 t * z t 0 + (-lam t - damping t + e22 t) * z t 1) -
              r ^ 2 * (2 * z t 0 * ((lam t - damping t + e11 t) * z t 0 + e12 t * z t 1))
          have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt barrier (barrier' t) t := by
            convert! ((hq t ht).pow 2).sub (((hp t ht).pow 2).const_mul (r ^ 2)) using 1
            simp [barrier']
          have hI : ∀ t ∈ Icc a b, barrier t ≤ 0 := by
            apply image_le_of_deriv_right_lt_deriv_boundary'
              (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
              (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
              (B := fun _ => (0 : ℝ)) (B' := fun _ => (0 : ℝ))
            · dsimp [barrier]
              rw [hminus]
              linarith [mul_nonneg (sq_nonneg r) (sq_nonneg (z a 0))]
            · exact continuousOn_const
            · exact fun t _ => (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
            · intro t ht heq
              have htc := Ico_subset_Icc_self ht
              have hsq : (z t 1) ^ 2 = r ^ 2 * (z t 0) ^ 2 := by
                dsimp [barrier] at heq
                linarith
              rcases herr t htc with ⟨h11, h12, h21, h22⟩
              exact (fun {p q lam damping lamMin eps r e11 e12 e21 e22 : ℝ}
              (hr : 0 < r) (hp : p ≠ 0) (hO : q ^ 2 = r ^ 2 * p ^ 2)
              (hlam : lamMin ≤ lam)
              (hV : |e11| ≤ eps) (hW : |e12| ≤ eps)
              (hX : |e21| ≤ eps) (hY : |e22| ≤ eps)
              (hG : eps * (1 + r) ^ 2 < 2 * lamMin * r) ↦ show 2 * q * (e21 * p + (-lam - damping + e22) * q) -
                r ^ 2 * (2 * p * ((lam - damping + e11) * p + e12 * q)) < 0 by
                  have hsq : q ^ 2 = (r * p) ^ 2 := by linarith [hO]
                  have hA0 : 0 < 2 * r * p ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hp)
                  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hq | hq <;> rw [hq]
                  · have h := mul_neg_of_pos_of_neg hA0
                          (upper_edge_factor_negative hr hlam hV hW hX hY hG)
                    linarith [h]
                  · have h := mul_neg_of_pos_of_neg hA0
                          (lower_edge_factor_negative hr hlam hV hW hX hY hG)
                    linarith [h]) hr (show z t 0 ≠ 0 by
                        intro hB
                        have hK : z t 1 = 0 := by
                          apply sq_eq_zero_iff.1
                          simpa only [hB, zero_pow (by decide : 2 ≠ 0), mul_zero] using hsq
                        apply hJ t htc
                        ext i
                        fin_cases i <;> simp [hB, hK]) hsq (hlam t htc)
                h11 h12 h21 h22 hG
          have hZ : ContinuousOn (z · 0) (Icc a b) :=
            fun t ht => (hp t ht).continuousAt.continuousWithinAt
          intro t ht
          have hU : 0 < z t 0 := by
            by_contra! hA2
            have hH : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
            obtain ⟨s, hs, hA1⟩ :=
              intermediate_value_Icc' ht.1 (hZ.mono hH) ⟨hA2, hplus.le⟩
            exact (show ∀ t ∈ Icc a b, z t 0 ≠ 0 by
                intro t ht hB
                have hA4 : (z t 1) ^ 2 ≤ 0 := by simpa [barrier, hB] using hI t ht
                have hK : z t 1 = 0 := sq_eq_zero_iff.1 (le_antisymm hA4 (sq_nonneg _))
                apply hJ t ht
                ext i
                fin_cases i <;> simp [hB, hK]) s (hH hs) hA1
          refine ⟨hU, abs_le_of_sq_le_sq ?_ (mul_nonneg hr.le hU.le)⟩
          have hb := hI t ht
          dsimp [barrier] at hb
          linarith) hab hr hG lam damping e11 e12 e21 e22
        hA hode hlam herr hplus hminus) hab hlamMin hC hS hlarge
    lam damping e11 e12 e21 e22 hA hode hlam herr hplus hminus
  have hA5 := (scaled_cone_conditions hlamMin hC hS hlarge).2.1
  let p' : ℝ → ℝ := fun t => (lam t - damping t + e11 t) * z t 0 + e12 t * z t 1
  have hp (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (z · 0) (p' t) t :=
    hasDerivAt_coordinate (hode t ht) 0
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      |p' t - (lam t - referenceDamping t) * z t 0| ≤ ((D + 2 * C) / S) * z t 0 := by
    rcases herr t ht with ⟨h11, h12, _, _⟩
    have h := relative_error_of_cone (lam := lam t) (hF t ht).1 (div_nonneg hC hS.le)
      (hF t ht).2 h11 h12 (hdamping t ht)
    exact h.trans (mul_le_mul_of_nonneg_right (show D / S + (C / S) * (1 + coneConstant lamMin C / S) ≤ (D + 2 * C) / S by
        have hN : (C / S) * (coneConstant lamMin C / S) ≤ C / S := by
          have h := mul_le_mul_of_nonneg_left (show coneConstant lamMin C / S ≤ 1 by linarith)
            (div_nonneg hC hS.le)
          simpa only [mul_one] using h
        calc
          D / S + (C / S) * (1 + coneConstant lamMin C / S) ≤ D / S + 2 * (C / S) := by
            linarith
          _ = (D + 2 * C) / S := by ring) (hF t ht).1.le)
  have hE := (fun {a b μ : ℝ} {p p' P rate : ℝ → ℝ} (hab : a ≤ b)
      (hPpos : ∀ t ∈ Icc a b, 0 < P t)
      (hP : ∀ t ∈ Icc a b, HasDerivAt P (rate t * P t) t)
      (hp : ∀ t ∈ Icc a b, HasDerivAt p (p' t) t)
      (hQ : ∀ t ∈ Icc a b, |p' t - rate t * p t| ≤ μ * p t) ↦ show ∀ t ∈ Icc a b,
        exp (-μ * (t - a)) * (p a / P a) * P t ≤ p t ∧
        p t ≤ exp (μ * (t - a)) * (p a / P a) * P t by
      let W : ℝ → ℝ → ℝ := fun m s => exp (m * (s - a)) * p s / P s
      let W' : ℝ → ℝ → ℝ := fun m s =>
        exp (m * (s - a)) / P s * (p' s + (m - rate s) * p s)
      have hd (m t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (W m) (W' m t) t :=
        (fun {p P : ℝ → ℝ} {p' rate μ a t : ℝ}
          (hp : HasDerivAt p p' t) (hP : HasDerivAt P (rate * P t) t) (hA3 : P t ≠ 0) ↦ show HasDerivAt (fun s => exp (μ * (s - a)) * p s / P s)
            (exp (μ * (t - a)) / P t * (p' + (μ - rate) * p t)) t by
            convert! ((show HasDerivAt (fun s => exp (μ * (s - a)))
                (exp (μ * (t - a)) * μ) t by simpa only [id, mul_one] using (((hasDerivAt_id t).sub_const a).const_mul μ).exp).fun_mul hp).fun_div hP hA3 using 1
            field_simp
            ring) (hp t ht) (hP t ht) (ne_of_gt (hPpos t ht))
      intro t ht
      have hlo := (show MonotoneOn (W μ) (Icc a b) by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
            (fun t ht => (hd μ t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hd μ t (interior_subset ht)).hasDerivWithinAt)
          intro t ht
          dsimp [W']
          apply mul_nonneg (div_nonneg (exp_pos _).le (hPpos t (interior_subset ht)).le)
          linarith [(abs_le.1 (hQ t (interior_subset ht))).1]) ⟨le_rfl, hab⟩ ht ht.1
      have hhi := (show AntitoneOn (W (-μ)) (Icc a b) by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
            (fun t ht => (hd (-μ) t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hd (-μ) t (interior_subset ht)).hasDerivWithinAt)
          intro t ht
          dsimp [W']
          apply mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (exp_pos _).le (hPpos t (interior_subset ht)).le)
          linarith [(abs_le.1 (hQ t (interior_subset ht))).2]) ⟨le_rfl, hab⟩ ht ht.1
      dsimp [W] at hlo hhi
      simp only [sub_self, mul_zero, exp_zero, one_mul] at hlo hhi
      constructor
      · have h := (le_div_iff₀ (hPpos t ht)).1 hlo
        have hN := mul_le_mul_of_nonneg_left h (exp_pos (-μ * (t - a))).le
        have he : exp (-μ * (t - a)) * exp (μ * (t - a)) = 1 := by
          rw [← exp_add]
          simp
        calc
          exp (-μ * (t - a)) * (p a / P a) * P t =
              exp (-μ * (t - a)) * (p a / P a * P t) := by ring
          _ ≤ exp (-μ * (t - a)) * (exp (μ * (t - a)) * p t) := hN
          _ = p t := by rw [← mul_assoc, he, one_mul]
      · have h := (div_le_iff₀ (hPpos t ht)).1 hhi
        have hN := mul_le_mul_of_nonneg_left h (exp_pos (μ * (t - a))).le
        have he : exp (μ * (t - a)) * exp (-μ * (t - a)) = 1 := by
          rw [← exp_add]
          simp
        calc
          p t = exp (μ * (t - a)) * (exp (-μ * (t - a)) * p t) := by
            rw [← mul_assoc, he, one_mul]
          _ ≤ exp (μ * (t - a)) * (p a / P a * P t) := hN
          _ = exp (μ * (t - a)) * (p a / P a) * P t := by ring) hab hPpos hP hp he
  intro t ht
  have hR : ((D + 2 * C) / S) * (t - a) ≤ (D + 2 * C) * L := by
    calc
      ((D + 2 * C) / S) * (t - a) ≤ ((D + 2 * C) / S) * (L * S) :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 a).trans hslot) (div_nonneg (by linarith) hS.le : 0 ≤ (D + 2 * C) / S)
      _ = (D + 2 * C) * L := by
        field_simp
  have hlo : exp (-(D + 2 * C) * L) ≤
      exp (-((D + 2 * C) / S) * (t - a)) := by
    apply exp_le_exp.2
    linarith
  have hT : 0 ≤ z a 0 / P a := div_nonneg hplus.le (hPpos a ⟨le_rfl, hab⟩).le
  refine ⟨(hF t ht).1, (hF t ht).2, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hT)
            (hPpos t ht).le).trans (hE t ht).1
  · exact (hE t ht).2.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.2 hR : exp (((D + 2 * C) / S) * (t - a)) ≤ exp ((D + 2 * C) * L)) hT) (hPpos t ht).le)

/-- Returning from the modal cone to `x=p+q`, `y=h*(p-q)` gives both the
positive radial amplitude and the ratio error used in equation (28). -/
theorem original_coordinate_bounds {p q h r : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (hcone : |q| ≤ r * p) :
    p / 2 ≤ p + q ∧ p + q ≤ 3 * p / 2 ∧
      |h * (p - q) / (p + q) - h| ≤ 4 * |h| * r := by
  have hq := abs_le.1 hcone
  have hrp : r * p ≤ p / 2 := by
    nlinarith
  have hA : p / 2 ≤ p + q := by linarith
  have hC : p + q ≤ 3 * p / 2 := by linarith
  have hB : 0 < p + q := by linarith
  refine ⟨hA, hC, ?_⟩
  have heq : h * (p - q) / (p + q) - h = (-2 * h * q) / (p + q) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hB]
  apply (div_le_iff₀ hB).2
  have hE : 2 * |h| * |q| ≤ 2 * |h| * (r * p) :=
    mul_le_mul_of_nonneg_left hcone (mul_nonneg (by norm_num) (abs_nonneg h))
  have hD : 4 * |h| * r * (p / 2) ≤ 4 * |h| * r * (p + q) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  simp only [abs_mul, abs_neg]
  rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

end NavierStokes.GrowingMode
