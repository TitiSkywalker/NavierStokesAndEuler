module

public import NavierStokes.PhysicalCoordinateBounds
public import NavierStokes.PressureStream
public import NavierStokes.ReservedPatches
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import NavierStokes.FiveProfileMoments
public import NavierStokes.FiveRowRank
public import NavierStokes.ParametricFlatFactor
public import NavierStokes.WeightedClasses
open ContinuousLinearMap

@[expose] public section

/-!
# The physical five-row mean update

The update is the constructed power-moment inverse, transported with the
physical length and velocity scales. Each moment carries its own scale.
-/

noncomputable section

namespace NavierStokes.MeanRankUpdate

open Set Function MeasureTheory Filter
open scoped BigOperators ContDiff Topology

abbrev Debt := FiveRowRank.Debt

noncomputable def scaleField (ell U : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => U * f (r / ell)

/-- Pressure, angular moment, and axial moment have distinct length powers. -/
noncomputable def scaleDebt (ell U : ℝ) (d : Debt) : Debt :=
  ![U ^ 2 * d 0, ell ^ 3 * U ^ 2 * d 1, ell ^ 2 * U ^ 2 * d 2]

noncomputable def normalizeDebt (ell U : ℝ) (d : Debt) : Debt :=
  ![d 0 / U ^ 2, d 1 / (ell ^ 3 * U ^ 2), d 2 / (ell ^ 2 * U ^ 2)]

theorem integral_scaled {ell} (hell : 0 < ell) c (f : ℝ → ℝ) :
    (∫ r, c * f (r / ell)) = ell * c * ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hell, smul_eq_mul]
  ring

theorem scaleField_tsupport {ell} (hell : 0 < ell) U a b {f}
    (hs : tsupport f ⊆ Ioo a b) : tsupport (scaleField ell U f) ⊆ Ioo (ell * a) (ell * b) := by
  intro r hr
  have hx := hs (closure_minimal (show support (scaleField ell U f) ⊆ {r | r / ell ∈ tsupport f} by
      intro r hr
      apply subset_closure
      intro hf
      exact hr (by simp [scaleField, hf])) ((isClosed_tsupport f).preimage (continuous_id.div_const ell) : IsClosed {r | r / ell ∈ tsupport f}) hr)
  exact ⟨by simpa [mul_comm ell a] using (lt_div_iff₀ hell).1 hx.1,
    by simpa [mul_comm ell b] using (div_lt_iff₀ hell).1 hx.2⟩

noncomputable def angularIncrement (lam C a b ell U : ℝ) (d : Debt) : ℝ → ℝ :=
  scaleField ell U (FiveRowRank.deltaV lam C a b (normalizeDebt ell U d))

noncomputable def desiredAxialIncrement (lam C a b ell U : ℝ) (d : Debt) : ℝ → ℝ :=
  scaleField ell U (FiveRowRank.gamma lam C a b (normalizeDebt ell U d))

noncomputable def background (lam C ell U : ℝ) : ℝ → ℝ :=
  scaleField ell U (FiveRowRank.background lam C)

/-- Equation (35) in physical units, with no assumed rank or inverse. -/
theorem physical_five_rows {lam C a b ell U} (hlam : 0 < lam) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) (hell : 0 < ell) (hU : U ≠ 0) (d : Debt) :
    FiveRowRank.FiveRows (background lam C ell U) (fun _ => 0) d
      (angularIncrement lam C a b ell U d) (desiredAxialIncrement lam C a b ell U d) := by
  have h := (fun {ell : ℝ} hell U {V G f g : ℝ → ℝ}
      {d : Debt} (h : FiveRowRank.FiveRows V G d f g) ↦ show FiveRowRank.FiveRows (scaleField ell U V) (scaleField ell U G)
        (scaleDebt ell U d) (scaleField ell U f) (scaleField ell U g) by
      rcases h with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(fun {ell : ℝ} hell U f ↦ show (∫ r, r ^ (2 : ℕ) * scaleField ell U f r) =
                  ell ^ 3 * U * ∫ x, x ^ (2 : ℕ) * f x by
                rw [(show (fun r => r ^ (2 : ℕ) * scaleField ell U f r) =
                    (fun r => (ell ^ 2 * U) * ((r / ell) ^ (2 : ℕ) * f (r / ell))) by
                    funext r
                    unfold scaleField
                    field_simp [hell.ne']), integral_scaled hell (ell ^ 2 * U) (fun x => x ^ (2 : ℕ) * f x)]
                ring) hell, h1, mul_zero]
      · rw [(fun {ell : ℝ} hell U f ↦ show (∫ r, r * scaleField ell U f r) = ell ^ 2 * U * ∫ x, x * f x by
                rw [(show (fun r => r * scaleField ell U f r) =
                    (fun r => (ell * U) * ((r / ell) * f (r / ell))) by
                    funext r
                    unfold scaleField
                    field_simp [hell.ne']), integral_scaled hell (ell * U) (fun x => x * f x)]
                ring) hell, h2, mul_zero]
      · rw [(fun {ell : ℝ} hell U (V f : ℝ → ℝ) ↦ show (∫ r, (2 * scaleField ell U V r / r) * scaleField ell U f r) =
                  U ^ 2 * ∫ x, (2 * V x / x) * f x by
                rw [(show (fun r => (2 * scaleField ell U V r / r) * scaleField ell U f r) =
                    (fun r => (U ^ 2 / ell) * ((2 * V (r / ell) / (r / ell)) * f (r / ell))) by
                    funext r
                    by_cases hr : r = 0
                    · simp [scaleField, hr]
                    · unfold scaleField
                      field_simp [hell.ne', hr]), integral_scaled hell (U ^ 2 / ell) (fun x => (2 * V x / x) * f x)]
                field_simp [hell.ne']) hell, h3]
        simp only [scaleDebt, Matrix.cons_val_zero]
        ring
      · rw [(fun {ell : ℝ} hell U (V G f g : ℝ → ℝ) ↦ show (∫ r, r ^ (2 : ℕ) *
                  (scaleField ell U G r * scaleField ell U f r + scaleField ell U V r * scaleField ell U g r)) =
                    ell ^ 3 * U ^ 2 * ∫ x, x ^ (2 : ℕ) * (G x * f x + V x * g x) by
                rw [(show (fun r => r ^ (2 : ℕ) *
                    (scaleField ell U G r * scaleField ell U f r + scaleField ell U V r * scaleField ell U g r)) =
                    (fun r => (ell ^ 2 * U ^ 2) *
                      ((r / ell) ^ (2 : ℕ) * (G (r / ell) * f (r / ell) + V (r / ell) * g (r / ell)))) by
                    funext r
                    unfold scaleField
                    field_simp [hell.ne']), integral_scaled hell (ell ^ 2 * U ^ 2) (fun x => x ^ (2 : ℕ) * (G x * f x + V x * g x))]
                ring) hell, h4]
        simp only [scaleDebt, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      · rw [(fun {ell : ℝ} hell U (V G f g : ℝ → ℝ) ↦ show (∫ r, 2 * r * scaleField ell U G r * scaleField ell U g r -
                  r * scaleField ell U V r * scaleField ell U f r) =
                    ell ^ 2 * U ^ 2 * ∫ x, 2 * x * G x * g x - x * V x * f x by
                rw [(show (fun r => 2 * r * scaleField ell U G r * scaleField ell U g r -
                    r * scaleField ell U V r * scaleField ell U f r) =
                    (fun r => (ell * U ^ 2) *
                      (2 * (r / ell) * G (r / ell) * g (r / ell) - (r / ell) * V (r / ell) * f (r / ell))) by
                    funext r
                    unfold scaleField
                    field_simp [hell.ne']), integral_scaled hell (ell * U ^ 2) (fun x => 2 * x * G x * g x - x * V x * f x)]
                ring) hell, h5]
        simp [scaleDebt]) hell U
    (FiveRowRank.five_rows lam C a b (normalizeDebt ell U d) hlam hC ha hab)
  rw [(fun {ell U : ℝ} (hell : ell ≠ 0) (hU : U ≠ 0) d ↦ show scaleDebt ell U (normalizeDebt ell U d) = d by
      ext i
      fin_cases i <;> simp [scaleDebt, normalizeDebt] <;> field_simp) hell.ne' hU] at h
  rw [(show scaleField ell U (fun _ => 0) = (fun _ => 0) by
      funext r
      simp [scaleField])] at h
  exact h

theorem desiredAxialIncrement_smooth lam C a b ell U d :
    ContDiff ℝ ∞ (desiredAxialIncrement lam C a b ell U d) := (fun {f : ℝ → ℝ} hf ↦ (contDiff_const.mul (hf.comp (contDiff_id.div_const ell)) : ContDiff ℝ ∞ (scaleField ell U f))) (FiveRowRank.gamma_contDiff _ _ _ _ _)

theorem angularIncrement_tsupport lam C a b U {ell} (hell : 0 < ell)
    (hab : a < b) d :
    tsupport (angularIncrement lam C a b ell U d) ⊆ Ioo (ell * a) (ell * b) :=
  scaleField_tsupport hell U a b (FiveRowRank.deltaV_tsupport_subset _ _ _ _ _ hab)

theorem desiredAxialIncrement_tsupport lam C a b U {ell} (hell : 0 < ell)
    (hab : a < b) d :
    tsupport (desiredAxialIncrement lam C a b ell U d) ⊆ Ioo (ell * a) (ell * b) :=
  scaleField_tsupport hell U a b (FiveRowRank.gamma_tsupport_subset _ _ _ _ _ hab)

theorem physical_rows_on_patch {lam C a b ell U} (hlam : 0 < lam) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) (hell : 0 < ell) (hU : U ≠ 0) (d : Debt)
    V G (hV : ∀ r ∈ Ioo (ell * a) (ell * b), V r = background lam C ell U r)
    (hG : ∀ r ∈ Ioo (ell * a) (ell * b), G r = 0) :
    FiveRowRank.FiveRows V G d (angularIncrement lam C a b ell U d)
      (desiredAxialIncrement lam C a b ell U d) := by
  have h := physical_five_rows hlam hC ha hab hell hU d
  have hv0 : ∀ r, r ∉ Ioo (ell * a) (ell * b) → angularIncrement lam C a b ell U d r = 0 := by
    intro r hr
    by_contra hn
    exact hr (angularIncrement_tsupport lam C a b U hell hab d (subset_closure hn))
  have hg0 : ∀ r, r ∉ Ioo (ell * a) (ell * b) → desiredAxialIncrement lam C a b ell U d r = 0 := by
    intro r hr
    by_contra hn
    exact hr (desiredAxialIncrement_tsupport lam C a b U hell hab d (subset_closure hn))
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · rw [← h.2.2.1]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      dsimp
      by_cases hr : r ∈ Ioo (ell * a) (ell * b)
      · rw [hV r hr]
      · rw [hv0 r hr]
        simp
  · rw [← h.2.2.2.1]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      dsimp
      by_cases hr : r ∈ Ioo (ell * a) (ell * b)
      · rw [hV r hr, hG r hr]
      · rw [hv0 r hr, hg0 r hr]
        simp
  · rw [← h.2.2.2.2]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      dsimp
      by_cases hr : r ∈ Ioo (ell * a) (ell * b)
      · rw [hV r hr, hG r hr]
      · rw [hv0 r hr, hg0 r hr]
        simp

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def scaleFamily (ell U : E → ℝ) (H : E × ℝ → ℝ) : ℝ × E → ℝ :=
  fun p => U p.2 * H (p.2, p.1 / ell p.2)

theorem scaleFamily_contDiffOn {S} {ell U} {H : E × ℝ → ℝ}
    (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hln : ∀ p ∈ S, ell p ≠ 0) (hH : ContDiffOn ℝ ∞ H (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (scaleFamily ell U H) (univ ×ˢ S) := (hU.comp contDiffOn_snd (fun _ hp => hp.2) : ContDiffOn ℝ ∞ (fun p : ℝ × E => U p.2) (univ ×ˢ S)).mul (hH.comp (contDiffOn_snd.prodMk (contDiffOn_fst.div (hl.comp contDiffOn_snd (fun _ hp => hp.2) : ContDiffOn ℝ ∞ (fun p : ℝ × E => ell p.2) (univ ×ˢ S)) (fun _ hp => hln _ hp.2)) : ContDiffOn ℝ ∞ (fun p => (p.2, p.1 / ell p.2)) (univ ×ˢ S)) (fun p hp => ⟨hp.2, mem_univ _⟩))

noncomputable def angularFamily (lam a b : ℝ) (ell U C : E → ℝ) (d : E → Debt) :
    ℝ × E → ℝ :=
  scaleFamily ell U (fun p => FiveRowRank.deltaV lam (C p.1) a b
    (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2)

noncomputable def desiredAxialFamily (lam a b : ℝ) (ell U C : E → ℝ) (d : E → Debt) :
    ℝ × E → ℝ :=
  scaleFamily ell U (fun p => FiveRowRank.gamma lam (C p.1) a b
    (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2)

theorem normalizeDebt_contDiffOn {S} {ell U} {d : E → Debt}
    (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hd : ContDiffOn ℝ ∞ d S) (hln : ∀ p ∈ S, ell p ≠ 0) (hUn : ∀ p ∈ S, U p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => normalizeDebt (ell p) (U p) (d p)) S := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact (contDiffOn_pi.1 hd 0).div (hU.pow 2) (fun p hp => pow_ne_zero _ (hUn p hp))
  · exact (contDiffOn_pi.1 hd 1).div ((hl.pow 3).mul (hU.pow 2))
      (fun p hp => mul_ne_zero (pow_ne_zero _ (hln p hp)) (pow_ne_zero _ (hUn p hp)))
  · exact (contDiffOn_pi.1 hd 2).div ((hl.pow 2).mul (hU.pow 2))
      (fun p hp => mul_ne_zero (pow_ne_zero _ (hln p hp)) (pow_ne_zero _ (hUn p hp)))

theorem angularFamily_contDiffOn lam a b {S} {ell U C}
    {d : E → Debt} (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hln : ∀ p ∈ S, ell p ≠ 0) (hUn : ∀ p ∈ S, U p ≠ 0)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (angularFamily lam a b ell U C d) (univ ×ˢ S) := scaleFamily_contDiffOn (S := S) (ell := ell) (U := U)
    (H := fun p => FiveRowRank.deltaV lam (C p.1) a b
      (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2) hl hU hln (FiveRowRank.deltaV_joint_contDiffOn lam a b (S := S) (C := C)
          (d := fun p => normalizeDebt (ell p) (U p) (d p)) hC (normalizeDebt_contDiffOn hl hU hd hln hUn : ContDiffOn ℝ ∞ (fun p => normalizeDebt (ell p) (U p) (d p)) S) hCn)

theorem desiredAxialFamily_contDiffOn lam a b {S} {ell U C}
    {d : E → Debt} (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hln : ∀ p ∈ S, ell p ≠ 0) (hUn : ∀ p ∈ S, U p ≠ 0)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (desiredAxialFamily lam a b ell U C d) (univ ×ˢ S) := scaleFamily_contDiffOn (S := S) (ell := ell) (U := U)
    (H := fun p => FiveRowRank.gamma lam (C p.1) a b
      (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2) hl hU hln (FiveRowRank.gamma_joint_contDiffOn lam a b (S := S) (C := C)
          (d := fun p => normalizeDebt (ell p) (U p) (d p)) hC (normalizeDebt_contDiffOn hl hU hd hln hUn : ContDiffOn ℝ ∞ (fun p => normalizeDebt (ell p) (U p) (d p)) S) hCn)

end Families

section SlowStream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slow source is independent of both periodic phase variables. -/
noncomputable def slowLift (f : ℝ × E → ℝ) : PressureStream.Lift E → ℝ :=
  fun p => f (p.1, p.2.1)

theorem slowLift_contDiff {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (slowLift f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem slowLift_supported {f : ℝ × E → ℝ} {a b}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (slowLift f) := by
  intro p hp
  exact hs hp

omit [NormedSpace ℝ E] in
theorem radial_integral_eq_interval {a b} {f : ℝ × E → ℝ}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) s :
    (∫ r in a..b, f (r, s)) = ∫ r, f (r, s) := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hc : Continuous (fun r => f (r, s)) := hf.comp (continuous_id.prodMk continuous_const)
  exact (show support (fun r => f (r, s)) ⊆ Ioo a b by
      simpa [interior_Icc] using hc.isOpen_support.subset_interior_iff.2
        (show support (fun r => f (r, s)) ⊆ Icc a b from fun r hr => hs hr)).trans Ioo_subset_Ioc_self

end SlowStream

section LinearConstruction

noncomputable def normalizeDebtLinearMap (ell U : ℝ) : Debt →ₗ[ℝ] Debt where
  toFun := normalizeDebt ell U
  map_add' d e := by
    ext i
    fin_cases i <;> simp [normalizeDebt, add_div]
  map_smul' c d := by
    ext i
    fin_cases i <;> simp [normalizeDebt, mul_div_assoc]

noncomputable def scaleFieldLinearMap (ell U : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := scaleField ell U
  map_add' f g := by ext r; simp [scaleField, mul_add]
  map_smul' c f := by ext r; simp [scaleField]; ring

noncomputable def angularLinearMap (lam C a b ell U : ℝ) : Debt →ₗ[ℝ] (ℝ → ℝ) :=
  (scaleFieldLinearMap ell U).comp
    ((FiveRowRank.deltaVLinearMap lam C a b).comp (normalizeDebtLinearMap ell U))

noncomputable def axialLinearMap (lam C a b ell U : ℝ) : Debt →ₗ[ℝ] (ℝ → ℝ) :=
  (scaleFieldLinearMap ell U).comp
    ((FiveRowRank.gammaLinearMap lam C a b).comp (normalizeDebtLinearMap ell U))

theorem linearMap_eq_sum {F} [AddCommMonoid F] [Module ℝ F]
    (L : Debt →ₗ[ℝ] F) d : L d = ∑ i, d i • L (Pi.single i 1) := by
  simpa [map_sum, map_smul] using congrArg L (pi_eq_sum_univ' d)

end LinearConstruction

section NormalizedGeometry

abbrev ModelPoint := PhysicalCoordinateBounds.Point

/-- The fixed shaped amplitude on the untouched patch. -/
noncomputable def shapedAmplitude (B η : ℝ) : ℝ := B / (1 + η ^ 2)

theorem shapedAmplitude_contDiff B : ContDiff ℝ ∞ (shapedAmplitude B) :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun η => by positivity)

theorem shapedAmplitude_ne_zero {B} (hB : B ≠ 0) η :
    shapedAmplitude B η ≠ 0 := div_ne_zero hB (by positivity)

noncomputable def modelLength (y : ModelPoint) : ℝ := Real.sqrt y.1
noncomputable def modelVelocity (A : ℝ) (y : ModelPoint) : ℝ := y.1 ^ (-A)
noncomputable def modelAmplitude (coord B : ℝ) (y : ModelPoint) : ℝ :=
  shapedAmplitude B (y.2.2 / y.1 ^ PhysicalCoordinateBounds.D coord)

theorem modelLength_contDiffOn :
    ContDiffOn ℝ ∞ modelLength PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  exact (contDiffAt_fst.sqrt (ne_of_gt hy)).contDiffWithinAt

theorem modelVelocity_contDiffOn A :
    ContDiffOn ℝ ∞ (modelVelocity A) PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  exact (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt

theorem modelAmplitude_contDiffOn coord B :
    ContDiffOn ℝ ∞ (modelAmplitude coord B) PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  exact ((shapedAmplitude_contDiff B).contDiffAt.comp y
    (contDiffAt_snd.snd.div (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy))
      (Real.rpow_pos_of_pos hy _).ne')).contDiffWithinAt

noncomputable def angularModel (coord A B lam a b : ℝ) (d : Debt) (y : ModelPoint) : ℝ :=
  angularFamily lam a b modelLength (modelVelocity A) (modelAmplitude coord B) (fun _ => d)
    (y.2.1, y)

noncomputable def axialModel (coord A B lam a b : ℝ) (d : Debt) (y : ModelPoint) : ℝ :=
  desiredAxialFamily lam a b modelLength (modelVelocity A) (modelAmplitude coord B) (fun _ => d)
    (y.2.1, y)

theorem angularModel_contDiffOn coord A B lam a b (hB : B ≠ 0) d :
    ContDiffOn ℝ ∞ (angularModel coord A B lam a b d) PhysicalCoordinateBounds.positiveTime := (angularFamily_contDiffOn lam a b (S := PhysicalCoordinateBounds.positiveTime)
      (ell := modelLength) (U := modelVelocity A) (C := modelAmplitude coord B) (d := fun _ => d)
      modelLength_contDiffOn (modelVelocity_contDiffOn A) (modelAmplitude_contDiffOn coord B)
      contDiffOn_const (fun y hy => (Real.sqrt_pos.2 hy).ne')
      (fun y hy => (Real.rpow_pos_of_pos hy _).ne')
      (fun y _ => shapedAmplitude_ne_zero hB _)).comp (((contDiff_fst.comp contDiff_snd).prodMk contDiff_id).contDiffOn)
    (fun y hy => ⟨mem_univ _, hy⟩)

theorem axialModel_contDiffOn coord A B lam a b (hB : B ≠ 0) d :
    ContDiffOn ℝ ∞ (axialModel coord A B lam a b d) PhysicalCoordinateBounds.positiveTime := (desiredAxialFamily_contDiffOn lam a b (S := PhysicalCoordinateBounds.positiveTime)
      (ell := modelLength) (U := modelVelocity A) (C := modelAmplitude coord B) (d := fun _ => d)
      modelLength_contDiffOn (modelVelocity_contDiffOn A) (modelAmplitude_contDiffOn coord B)
      contDiffOn_const (fun y hy => (Real.sqrt_pos.2 hy).ne')
      (fun y hy => (Real.rpow_pos_of_pos hy _).ne')
      (fun y _ => shapedAmplitude_ne_zero hB _)).comp (((contDiff_fst.comp contDiff_snd).prodMk contDiff_id).contDiffOn)
    (fun y hy => ⟨mem_univ _, hy⟩)

noncomputable def modelBox (qlo qhi rlo rhi : ℝ) : Set ModelPoint :=
  Icc qlo qhi ×ˢ (Icc rlo rhi ×ˢ Icc (-1 : ℝ) 1)

noncomputable def modelToInverse (coord : ℝ) (y : ModelPoint) : ModelPoint :=
  (y.1, (y.2.1, y.2.2 * y.1 ^ PhysicalCoordinateBounds.D coord))

theorem modelBox_slope_pos {coord qlo qhi rlo rhi} (hc : 0 < coord) (hc1 : coord < 1)
    (hqlo : 0 < qlo) {y} (hy : y ∈ modelBox qlo qhi rlo rhi) :
    0 < SimilarityCoordinates.scalarSlope coord (modelToInverse coord y).2.2
      (modelToInverse coord y).1 := by
  rw [(fun {q : ℝ} hq (coord R η : ℝ) ↦ show SimilarityCoordinates.scalarSlope coord (modelToInverse coord (q, R, η)).2.2
        (modelToInverse coord (q, R, η)).1 = 1 - coord * η ^ 2 by
      simp only [modelToInverse, SimilarityCoordinates.scalarSlope, mul_pow]
      calc
        1 - η ^ 2 * (q ^ PhysicalCoordinateBounds.D coord) ^ 2 * coord * q ^ (coord - 1) =
          1 - coord * η ^ 2 * ((q ^ PhysicalCoordinateBounds.D coord) ^ 2 * q ^ (coord - 1)) := by ring
        _ = 1 - coord * η ^ 2 := by rw [(show (q ^ PhysicalCoordinateBounds.D coord) ^ (2 : ℕ) * q ^ (coord - 1) = 1 by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
            norm_num only [Nat.cast_ofNat]
            rw [(show PhysicalCoordinateBounds.D coord * (2 : ℝ) + (coord - 1) = 0 by
                unfold PhysicalCoordinateBounds.D
                ring), Real.rpow_zero]), mul_one]) (hqlo.trans_le hy.1.1)]
  linarith [mul_le_mul_of_nonneg_left (show y.2.2 ^ 2 ≤ 1 by nlinarith [hy.2.2.1, hy.2.2.2]) hc.le]

end NormalizedGeometry

section ClassTools

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem finiteJetBounds_of_orderBounds (f : D → ℝ) S
    (h : ∀ j, ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ∀ m, ∃ C, 0 ≤ C ∧ JetBounds.FiniteJetBound m f S C := by
  intro m
  induction m with
  | zero =>
      obtain ⟨C, hC, hb⟩ := h 0
      refine ⟨C, hC, ?_⟩
      intro j hj x hx
      have hj0 : j = 0 := by omega
      subst j
      exact hb x hx
  | succ m ih =>
      obtain ⟨A, hA, hD⟩ := ih
      obtain ⟨B, hB, hE⟩ := h (m + 1)
      refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
      intro j hj x hx
      by_cases hjm : j ≤ m
      · exact (hD j hjm x hx).trans (le_max_left _ _)
      · have hje : j = m + 1 := by omega
        subst j
        exact (hE x hx).trans (le_max_right _ _)

theorem iteratedFDeriv_comp_linear {f : F → ℝ} {S}
    (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (L : D →L[ℝ] F) j
    {x} (hx : L x ∈ S) :
    iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ => L) := by
  have hA := hS.preimage L.continuous
  have hd := L.iteratedFDerivWithin_comp_right hf hS.uniqueDiffOn hA.uniqueDiffOn hx
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le
  rwa [iteratedFDerivWithin_of_isOpen j hA hx, iteratedFDerivWithin_of_isOpen j hS hx] at hd

theorem iteratedFDeriv_congr_germ {f g : D → ℝ} {x}
    (he : f =ᶠ[𝓝 x] g) j : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  simpa [iteratedFDerivWithin_univ] using (show f =ᶠ[𝓝[univ] x] g by simpa [nhdsWithin_univ] using he).iteratedFDerivWithin_eq he.self_of_nhds j

/-- An interior support and genuine finite jet bounds convert! a fixed
coefficient to the weighted mean class. -/
theorem meanClass_of_interior_support s (f : D → ℝ)
    (hf : ContDiffOn ℝ ∞ f s.domain)
    (hb : ∀ m, ∃ C, 0 ≤ C ∧ JetBounds.FiniteJetBound m f s.domain C)
    {K} (hK : IsClosed K) (hzero : ∀ x ∈ s.domain, x ∉ K → f x = 0)
    (hz : ∃ δ, 0 < δ ∧ ∀ x ∈ s.domain, x ∈ K → δ ≤ s.zeta x) :
    WeightedClasses.MeanClass s 0 (fun _ => f) := by
  obtain ⟨δ, hδ, hz⟩ := hz
  refine ⟨fun _ x hx => s.zeta_nonneg x hx, fun _ => hf, ?_⟩
  intro m
  obtain ⟨C, hC, hA⟩ := hb m
  refine ⟨C / δ, div_nonneg hC hδ.le, 0, ?_⟩
  intro n x hx j hj
  simp [WeightedClasses.majorant, Real.rpow_zero, pow_zero, mul_one]
  by_cases hxK : x ∈ K
  · calc
      ‖iteratedFDeriv ℝ j f x‖ ≤ C := hA j hj x hx
      _ = (C / δ) * δ := by field_simp
      _ ≤ (C / δ) * s.zeta x :=
        mul_le_mul_of_nonneg_left (hz x hx hxK) (div_nonneg hC hδ.le)
  · have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [s.isOpen_domain.mem_nhds hx, hK.isOpen_compl.mem_nhds hxK] with y hy hyK
      exact hzero y hy hyK
    rw [iteratedFDeriv_congr_germ he j, iteratedFDeriv_fun_zero]
    simp [Pi.zero_apply, norm_zero]
    exact mul_nonneg (div_nonneg hC hδ.le) (s.zeta_nonneg x hx)

end ClassTools

section ChartFields

abbrev ChartPoint := PressureStream.Lift PressureStream.Plane

/-- `(R,(T,Z),Y)` to the actual inverse-coordinate variables `(T,R,Z)`. -/
noncomputable def chartInput : ChartPoint →L[ℝ] ModelPoint :=
  (((fst ℝ ℝ ℝ).comp
    ((fst ℝ PressureStream.Plane PressureStream.Plane).comp
      (snd ℝ ℝ (PressureStream.Plane × PressureStream.Plane))))).prod
  ((fst ℝ ℝ (PressureStream.Plane × PressureStream.Plane)).prod
    ((snd ℝ ℝ ℝ).comp
      ((fst ℝ PressureStream.Plane PressureStream.Plane).comp
        (snd ℝ ℝ (PressureStream.Plane × PressureStream.Plane)))))

@[simp] theorem chartInput_apply p : chartInput p = (p.2.1.1, p.1, p.2.1.2) := rfl

noncomputable def chartQ (coord : ℝ) (p : ChartPoint) : ℝ :=
  PhysicalCoordinateBounds.qCoord coord (chartInput p)

noncomputable def chartEta (coord : ℝ) (p : ChartPoint) : ℝ :=
  PhysicalCoordinateBounds.etaCoord coord (chartInput p)

noncomputable def chartKernel (coord : ℝ) (g : ModelPoint → ℝ) : ChartPoint → ℝ :=
  (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) ∘ chartInput

noncomputable def chartAngular (coord A B lam a b : ℝ) (d : ChartPoint → Debt) (p : ChartPoint) : ℝ :=
  angularIncrement lam (shapedAmplitude B (chartEta coord p)) a b
    (Real.sqrt (chartQ coord p)) (chartQ coord p ^ (-A)) (d p) p.1

noncomputable def chartAxial (coord A B lam a b : ℝ) (d : ChartPoint → Debt) (p : ChartPoint) : ℝ :=
  desiredAxialIncrement lam (shapedAmplitude B (chartEta coord p)) a b
    (Real.sqrt (chartQ coord p)) (chartQ coord p ^ (-A)) (d p) p.1

theorem chartKernel_contDiffOn {coord} (hc : 0 < coord) (hc1 : coord < 1)
    {S} (hS : ∀ p ∈ S, chartInput p ∈ PhysicalCoordinateBounds.positiveTime)
    {g : ModelPoint → ℝ} (hg : ContDiffOn ℝ ∞ g PhysicalCoordinateBounds.positiveTime) :
    ContDiffOn ℝ ∞ (chartKernel coord g) S :=
  (PhysicalCoordinateBounds.pullback_contDiffOn hc hc1 hg).comp chartInput.contDiff.contDiffOn hS

/-- All stripped jets of the actual inverse-coordinate pullback are uniformly
bounded, with no band in either the coefficient or the constant. -/
theorem chartKernel_finiteJetBounds {coord qlo qhi rlo rhi}
    (hc : 0 < coord) (hc1 : coord < 1) (hqlo : 0 < qlo) {S}
    (hT : ∀ p ∈ S, chartInput p ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : ∀ p ∈ S, chartQ coord p ∈ Icc qlo qhi) (hR : ∀ p ∈ S, p.1 ∈ Icc rlo rhi)
    {g : ModelPoint → ℝ} (hg : ContDiffOn ℝ ∞ g PhysicalCoordinateBounds.positiveTime) :
    ∀ m, ∃ C, 0 ≤ C ∧ JetBounds.FiniteJetBound m (chartKernel coord g) S C := by
  apply finiteJetBounds_of_orderBounds
  intro j
  obtain ⟨C, hC, hb⟩ := (fun {coord qlo qhi rlo rhi : ℝ}
      (hc : 0 < coord) (hc1 : coord < 1) (hqlo : 0 < qlo) {g : ModelPoint → ℝ}
      (hg : ContDiffOn ℝ ∞ g PhysicalCoordinateBounds.positiveTime) j ↦ show ∃ C, 0 ≤ C ∧ ∀ p ∈ PhysicalCoordinateBounds.positiveTime,
        PhysicalCoordinateBounds.qCoord coord p ∈ Icc qlo qhi → p.2.1 ∈ Icc rlo rhi →
        ‖iteratedFDeriv ℝ j (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) p‖ ≤ C by
      obtain ⟨C, hC⟩ := ((fun {qlo qhi rlo rhi : ℝ} (hqlo : 0 < qlo) coord ↦ show IsCompact (modelToInverse coord '' modelBox qlo qhi rlo rhi) by
          exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
            (((show ContDiffOn ℝ ∞ (modelToInverse coord) PhysicalCoordinateBounds.positiveTime by
                intro y hy
                exact (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
                  (contDiffAt_snd.snd.mul (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy))))).contDiffWithinAt)).continuousOn.mono (fun _ hy => hqlo.trans_le hy.1.1))) (qlo := qlo) (qhi := qhi) (rlo := rlo) (rhi := rhi) hqlo coord).exists_bound_of_continuousOn (show ContinuousOn (PhysicalCoordinateBounds.inverseJet coord g j)
          (modelToInverse coord '' modelBox qlo qhi rlo rhi) by
          intro y hy
          rcases hy with ⟨z, hz, rfl⟩
          have hq : 0 < (modelToInverse coord z).1 := hqlo.trans_le hz.1.1
          exact (PhysicalCoordinateBounds.inverseJet_contDiffAt hq
            (modelBox_slope_pos hc hc1 hqlo hz).ne'
            (hg.contDiffAt (PhysicalCoordinateBounds.positiveTime_isOpen.mem_nhds hq)) j).continuousAt.continuousWithinAt)
      refine ⟨max C 0, le_max_right _ _, ?_⟩
      intro p hp hq hR
      rw [PhysicalCoordinateBounds.iteratedFDeriv_comp_inverse hc hc1 hg j hp]
      exact (hC _ ((fun {coord qlo qhi rlo rhi : ℝ}
          (hc : 0 < coord) (hc1 : coord < 1) {p : ModelPoint}
          (hp : p ∈ PhysicalCoordinateBounds.positiveTime)
          (hq : PhysicalCoordinateBounds.qCoord coord p ∈ Icc qlo qhi) (hR : p.2.1 ∈ Icc rlo rhi) ↦ show PhysicalCoordinateBounds.inverseCoordinates coord p ∈
            modelToInverse coord '' modelBox qlo qhi rlo rhi by
          have hη := SimilarityCoordinates.coordinateEta_abs_lt_one hc hc1
            (p := (p.1, p.2.2)) hp
          refine ⟨(PhysicalCoordinateBounds.qCoord coord p, p.2.1,
            PhysicalCoordinateBounds.etaCoord coord p), ⟨hq, hR, ?_⟩, ?_⟩
          · exact ⟨(abs_lt.1 hη).1.le, (abs_lt.1 hη).2.le⟩
          · simp only [modelToInverse, PhysicalCoordinateBounds.inverseCoordinates,
              PhysicalCoordinateBounds.etaCoord]
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (PhysicalCoordinateBounds.qCoord_pos hc hc1 hp) _).ne']) hc hc1 hp hq hR)).trans (le_max_left _ _)) (qhi := qhi) (rlo := rlo) (rhi := rhi)
    hc hc1 hqlo hg j
  refine ⟨C, hC, ?_⟩
  intro p hp
  change ‖iteratedFDeriv ℝ j ((g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) ∘ chartInput) p‖ ≤ C
  rw [iteratedFDeriv_comp_linear PhysicalCoordinateBounds.positiveTime_isOpen
    (PhysicalCoordinateBounds.pullback_contDiffOn hc hc1 hg) chartInput j (hT p hp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) (chartInput p)‖ *
        ‖chartInput‖ ^ j := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ j (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) (chartInput p))
        (fun _ => chartInput)
    _ ≤ C * 1 := mul_le_mul (hb _ (hT p hp) (hq p hp) (hR p hp))
      (pow_le_one₀ (norm_nonneg _) (show ‖chartInput‖ ≤ 1 by
          apply opNorm_le_bound _ zero_le_one
          intro p
          simp only [one_mul, Prod.norm_def]
          apply max_le
          · aesop
          · exact max_le (le_max_left _ _) ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))) (pow_nonneg (norm_nonneg _) _) hC
    _ = C := mul_one _

end ChartFields

section RankClass

noncomputable def supportBand (a b qlo qhi : ℝ) : Set ChartPoint :=
  Prod.fst ⁻¹' Icc (Real.sqrt qlo * a) (Real.sqrt qhi * b)

theorem supportBand_isClosed a b qlo qhi : IsClosed (supportBand a b qlo qhi) :=
  isClosed_Icc.preimage continuous_fst

theorem angular_kernel_zero {coord A B lam a b qlo qhi} (ha : 0 < a) (hab : a < b)
    (hqlo : 0 < qlo) d {p} (hq : chartQ coord p ∈ Icc qlo qhi)
    (hp : p ∉ supportBand a b qlo qhi) :
    chartKernel coord (angularModel coord A B lam a b d) p = 0 := by
  by_contra hn
  change angularIncrement lam (shapedAmplitude B (chartEta coord p)) a b
    (Real.sqrt (chartQ coord p)) (chartQ coord p ^ (-A)) d p.1 ≠ 0 at hn
  have hs := angularIncrement_tsupport lam (shapedAmplitude B (chartEta coord p)) a b
    (chartQ coord p ^ (-A)) (Real.sqrt_pos.2 (hqlo.trans_le hq.1 : 0 < chartQ coord p)) hab d (subset_closure hn)
  apply hp
  exact ⟨(mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq.1) ha.le).trans hs.1.le,
    hs.2.le.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq.2) (ha.trans hab).le)⟩

theorem axial_kernel_zero {coord A B lam a b qlo qhi} (ha : 0 < a) (hab : a < b)
    (hqlo : 0 < qlo) d {p} (hq : chartQ coord p ∈ Icc qlo qhi)
    (hp : p ∉ supportBand a b qlo qhi) :
    chartKernel coord (axialModel coord A B lam a b d) p = 0 := by
  by_contra hn
  change desiredAxialIncrement lam (shapedAmplitude B (chartEta coord p)) a b
    (Real.sqrt (chartQ coord p)) (chartQ coord p ^ (-A)) d p.1 ≠ 0 at hn
  have hs := desiredAxialIncrement_tsupport lam (shapedAmplitude B (chartEta coord p)) a b
    (chartQ coord p ^ (-A)) (Real.sqrt_pos.2 (hqlo.trans_le hq.1 : 0 < chartQ coord p)) hab d (subset_closure hn)
  apply hp
  exact ⟨(mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq.1) ha.le).trans hs.1.le,
    hs.2.le.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq.2) (ha.trans hab).le)⟩

/-- Equation (35) maps the slow defect class `S_α` to `M_α` in every finite
stripped jet, uniformly over the band index. -/
theorem rank_update_meanClass s
    {coord A B lam a b qlo qhi rlo rhi α} (hc : 0 < coord) (hc1 : coord < 1)
    (ha : 0 < a) (hab : a < b) (hB : B ≠ 0) (hqlo : 0 < qlo)
    (hT : ∀ p ∈ s.domain, chartInput p ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : ∀ p ∈ s.domain, chartQ coord p ∈ Icc qlo qhi)
    (hR : ∀ p ∈ s.domain, p.1 ∈ Icc rlo rhi)
    (hz : ∃ δ, 0 < δ ∧ ∀ p ∈ s.domain, p ∈ supportBand a b qlo qhi → δ ≤ s.zeta p)
    {d} (hd : WeightedClasses.UnweightedClass s α d) :
    WeightedClasses.MeanClass s α (fun n => chartAngular coord A B lam a b (d n)) ∧
      WeightedClasses.MeanClass s α (fun n => chartAxial coord A B lam a b (d n)) := by
  have hk (i : Fin 3) := (fun s
      {coord A B lam a b qlo qhi rlo rhi : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
      (ha : 0 < a) (hab : a < b) (hB : B ≠ 0) (hqlo : 0 < qlo)
      (hT : ∀ p ∈ s.domain, chartInput p ∈ PhysicalCoordinateBounds.positiveTime)
      (hq : ∀ p ∈ s.domain, chartQ coord p ∈ Icc qlo qhi)
      (hR : ∀ p ∈ s.domain, p.1 ∈ Icc rlo rhi)
      (hz : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ s.domain, p ∈ supportBand a b qlo qhi → δ ≤ s.zeta p)
      d ↦ show WeightedClasses.MeanClass s 0 (fun _ => chartKernel coord (angularModel coord A B lam a b d)) ∧
        WeightedClasses.MeanClass s 0 (fun _ => chartKernel coord (axialModel coord A B lam a b d)) by
      constructor
      · exact meanClass_of_interior_support s _
          (chartKernel_contDiffOn hc hc1 hT (angularModel_contDiffOn _ _ _ _ _ _ hB d))
          (chartKernel_finiteJetBounds hc hc1 hqlo hT hq hR (angularModel_contDiffOn _ _ _ _ _ _ hB d))
          (supportBand_isClosed a b qlo qhi)
          (fun p hp hC => angular_kernel_zero ha hab hqlo d (hq p hp) hC) hz
      · exact meanClass_of_interior_support s _
          (chartKernel_contDiffOn hc hc1 hT (axialModel_contDiffOn _ _ _ _ _ _ hB d))
          (chartKernel_finiteJetBounds hc hc1 hqlo hT hq hR (axialModel_contDiffOn _ _ _ _ _ _ hB d))
          (supportBand_isClosed a b qlo qhi)
          (fun p hp hC => axial_kernel_zero ha hab hqlo d (hq p hp) hC) hz) (A := A) (B := B) (lam := lam) s
    hc hc1 ha hab hB hqlo hT hq hR hz (Pi.single i 1)
  have hA (i : Fin 3) : WeightedClasses.UnweightedClass s α (fun n p => d n p i) :=
    hd.map (proj i)
  constructor
  · have ht (i : Fin 3) : WeightedClasses.MemClass s (fun _ p => s.zeta p) α
        (fun n p => d n p i * chartKernel coord (angularModel coord A B lam a b (Pi.single i 1)) p) := by
      simpa [add_zero, one_mul] using (hA i).mul (hk i).1
    have hs := WeightedClasses.MemClass.sum Finset.univ _
      (fun _ p hp => s.zeta_nonneg p hp) (fun i _ => ht i)
    rw [(show (fun n => chartAngular coord A B lam a b (d n)) =
        (fun n p => ∑ i, d n p i *
          chartKernel coord (angularModel coord A B lam a b (Pi.single i 1)) p) by
        funext n p
        exact (fun (coord A B lam a b : ℝ) d p ↦ (((fun (lam C a b ell U : ℝ) d r ↦ show angularIncrement lam C a b ell U d r =
            ∑ i, d i * angularIncrement lam C a b ell U (Pi.single i 1) r by
                simpa [angularLinearMap, LinearMap.comp_apply, scaleFieldLinearMap,
                  normalizeDebtLinearMap, LinearMap.coe_mk, AddHom.coe_mk, FiveRowRank.deltaVLinearMap_apply,
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul, angularIncrement] using (congrFun (linearMap_eq_sum (angularLinearMap lam C a b ell U) d) r)) _ _ _ _ _ _ _ _) : chartAngular coord A B lam a b d p = ∑ i, d p i *
          chartKernel coord (angularModel coord A B lam a b (Pi.single i 1)) p)) _ _ _ _ _ _ _ _)]
    exact hs
  · have ht (i : Fin 3) : WeightedClasses.MemClass s (fun _ p => s.zeta p) α
        (fun n p => d n p i * chartKernel coord (axialModel coord A B lam a b (Pi.single i 1)) p) := by
      simpa [add_zero, one_mul] using (hA i).mul (hk i).2
    rw [(show (fun n => chartAxial coord A B lam a b (d n)) =
        (fun n p => ∑ i, d n p i *
          chartKernel coord (axialModel coord A B lam a b (Pi.single i 1)) p) by
        funext n p
        exact (fun (coord A B lam a b : ℝ) d p ↦ (((fun (lam C a b ell U : ℝ) d r ↦ show desiredAxialIncrement lam C a b ell U d r =
            ∑ i, d i * desiredAxialIncrement lam C a b ell U (Pi.single i 1) r by
                simpa [axialLinearMap, LinearMap.comp_apply, scaleFieldLinearMap,
                  normalizeDebtLinearMap, LinearMap.coe_mk, AddHom.coe_mk, FiveRowRank.gammaLinearMap_apply,
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul, desiredAxialIncrement] using (congrFun (linearMap_eq_sum (axialLinearMap lam C a b ell U) d) r)) _ _ _ _ _ _ _ _) : chartAxial coord A B lam a b d p = ∑ i, d p i *
          chartKernel coord (axialModel coord A B lam a b (Pi.single i 1)) p)) _ _ _ _ _ _ _ _)]
    exact (WeightedClasses.MemClass.sum Finset.univ _
        (fun _ p hp => s.zeta_nonneg p hp) (fun i _ => ht i))

end RankClass

section ConcreteStrip

noncomputable def normalizedDomain (coord qlo qhi rlo rhi : ℝ) : Set ChartPoint :=
  {p | chartInput p ∈ PhysicalCoordinateBounds.positiveTime ∧
    chartQ coord p ∈ Ioo qlo qhi ∧ p.1 ∈ Ioo rlo rhi}

theorem normalizedDomain_isOpen {coord} (hc : 0 < coord) (hc1 : coord < 1)
    qlo qhi rlo rhi : IsOpen (normalizedDomain coord qlo qhi rlo rhi) := by
  apply isOpen_iff_mem_nhds.2
  intro p hp
  exact inter_mem ((PhysicalCoordinateBounds.positiveTime_isOpen.preimage chartInput.continuous).mem_nhds hp.1 : chartInput ⁻¹' PhysicalCoordinateBounds.positiveTime ∈ 𝓝 p) (inter_mem (((PhysicalCoordinateBounds.qCoord_contDiffAt hc hc1 hp.1).continuousAt.comp
      chartInput.continuous.continuousAt : ContinuousAt (chartQ coord) p).preimage_mem_nhds (isOpen_Ioo.mem_nhds hp.2.1) : (chartQ coord) ⁻¹' Ioo qlo qhi ∈ 𝓝 p) ((isOpen_Ioo.preimage continuous_fst).mem_nhds hp.2.2 : Prod.fst ⁻¹' Ioo rlo rhi ∈ 𝓝 p))

end ConcreteStrip

section PhysicalChart

end PhysicalChart

section FinalClass

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem meanClass_congr_on {s} {α}
    {f g : ℕ → D → ℝ} (hf : WeightedClasses.MeanClass s α f)
    (he : ∀ n x, x ∈ s.domain → g n x = f n x) : WeightedClasses.MeanClass s α g := by
  refine ⟨hf.weight_nonneg, fun n => (hf.smooth n).congr (fun x hx => he n x hx), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n x hx j hj
  rw [iteratedFDeriv_congr_germ (show g n =ᶠ[𝓝 x] f n by
      filter_upwards [s.isOpen_domain.mem_nhds hx] with y hy
      exact he n y hy) j]
  exact hb n x hx j hj

end FinalClass

section ShapedPatch

end ShapedPatch

section ActualStream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the input geometry and defect family occur in this record. -/
structure SmoothFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  lam : ℝ
  a : ℝ
  b : ℝ
  length : E → ℝ
  velocity : E → ℝ
  amplitude : E → ℝ
  debt : E → Debt
  lam_pos : 0 < lam
  a_pos : 0 < a
  ordered : a < b
  length_pos : ∀ s, 0 < length s
  velocity_ne : ∀ s, velocity s ≠ 0
  amplitude_ne : ∀ s, amplitude s ≠ 0
  length_smooth : ContDiff ℝ ∞ length
  velocity_smooth : ContDiff ℝ ∞ velocity
  amplitude_smooth : ContDiff ℝ ∞ amplitude
  debt_smooth : ContDiff ℝ ∞ debt

namespace SmoothFamily

noncomputable def desired (F : SmoothFamily E) : ℝ × E → ℝ :=
  desiredAxialFamily F.lam F.a F.b F.length F.velocity F.amplitude F.debt

noncomputable def potential (F : SmoothFamily E) (power lo hi M : ℝ)
    (v : PressureStream.Plane) : PressureStream.Lift E → ℝ :=
  PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift F.desired)

noncomputable def axial (F : SmoothFamily E) (power lo hi M : ℝ)
    (v : PressureStream.Plane) : PressureStream.Lift E → ℝ :=
  PressureStream.streamGamma (PressureStream.physicalSpeed power M) ((0 : E), v)
    (F.potential power lo hi M v)

end SmoothFamily

end ActualStream

namespace SmoothFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end SmoothFamily

section ReservedMeanPatch

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ReservedMeanPatch

section PrimitiveKernels

/-- A smooth formula for `r⁻¹∫₀ʳ s f(s) ds`, also defined at the axis. -/
noncomputable def scaledPrimitive (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * ∫ t in (0 : ℝ)..1, t * f (r * t)

theorem scaledPrimitive_eq_integral f {r} (hr : r ≠ 0) :
    scaledPrimitive f r = (∫ s in (0 : ℝ)..r, s * f s) / r := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun s => s * f s) r
  simp [smul_eq_mul, mul_zero, mul_one] at h
  rw [(show (fun t => r * t * f (r * t)) = (fun t => r * (t * f (r * t))) by
      funext t
      ring), intervalIntegral.integral_const_mul] at h
  unfold scaledPrimitive
  rw [← h]
  field_simp

theorem scaledPrimitive_zero_of_support {l u r} (hl : 0 < l) (_ : l < u)
    {f} (hs : tsupport f ⊆ Ioo l u) (hm : (∫ s, s * f s) = 0)
    (hr : r ∉ Ioo l u) : scaledPrimitive f r = 0 := by
  by_cases hrl : r ≤ l
  · have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (r * t) = 0 := by
      by_contra hn
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hrl ht.1).trans
          (mul_le_of_le_one_right hl.le ht.2) : r * t ≤ l)) (hs (subset_closure hn)).1
    unfold scaledPrimitive
    rw [(show (∫ t in (0 : ℝ)..1, t * f (r * t)) = 0 by
        calc
          _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            dsimp
            rw [hz t (by simpa using ht), mul_zero]
          _ = 0 := by simp), mul_zero]
  · have hru : u ≤ r := le_of_not_gt (hr ⟨lt_of_not_ge hrl, ·⟩)
    rw [scaledPrimitive_eq_integral f (hl.trans (lt_of_not_ge hrl) : 0 < r).ne']
    rw [(show (∫ s in (0 : ℝ)..r, s * f s) = ∫ s, s * f s by
        apply intervalIntegral.integral_eq_integral_of_support_subset
        intro s hs0
        have hsu := hs (subset_closure (show f s ≠ 0 by
            intro hz
            exact hs0 (by simp [hz])))
        exact ⟨hl.trans hsu.1, hsu.2.le.trans hru⟩), hm, zero_div]

private theorem scaled_integrand_contDiffAt {g : ModelPoint → ℝ} (y : ModelPoint) (t : ℝ)
    (hg : ContDiffAt ℝ ∞ g (y.1, y.2.1 * t, y.2.2)) :
    ContDiffAt ℝ ∞ (fun z => z.2 * g (z.1.1, z.1.2.1 * z.2, z.1.2.2)) (y, t) := contDiffAt_snd.mul (hg.comp (y, t) (contDiffAt_fst.fst.prodMk
      ((contDiffAt_fst.snd.fst.mul contDiffAt_snd).prodMk contDiffAt_fst.snd.snd) : ContDiffAt ℝ ∞
      (fun z : ModelPoint × ℝ => (z.1.1, z.1.2.1 * z.2, z.1.2.2)) (y, t)))

end PrimitiveKernels

section PrimitiveClass

end PrimitiveClass

section ExactPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The stream is the ordinary zero-axis primitive for a slow zero-mass
source. Thus neither its cutoff nor its transport parameter changes it. -/
theorem slow_streamPotential_eq_scaledPrimitive {lo hi power M}
    (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) v
    {f} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported lo hi f)
    (hm : ∀ s, (∫ r, r * f (r, s)) = 0) (p : PressureStream.Lift E) :
    PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
      scaledPrimitive (fun r => f (r, p.2.1)) p.1 := by
  have hc : Continuous (fun r => f (r, p.2.1)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hA (r : ℝ) (hr : r ≤ lo) : f (r, p.2.1) = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr) ((show support (fun r => f (r, p.2.1)) ⊆ Ioo lo hi by
        simpa [interior_Icc] using hc.isOpen_support.subset_interior_iff.2
          (show support (fun r => f (r, p.2.1)) ⊆ Icc lo hi from fun r hr => hs hr)) hn).1
  by_cases hr : lo ≤ p.1
  · rw [(fun {lo hi power M : ℝ}
      (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) v
      {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported lo hi f)
      (hm : ∀ s, (∫ r, r * f (r, s)) = 0) p (hr : lo ≤ p.1) ↦ show PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
        (∫ r in lo..p.1, r * f (r, p.2.1)) / p.1 by
      unfold PressureStream.streamPotential PressureStream.divideRadius
      rw [RadialPullback.physicalCompact_eq_radialIntegral hlo horder hp
        (PressureStream.weightedSource_contDiff (slowLift_contDiff hf))
        (PressureStream.weightedSource_supported (slowLift_supported hs)) M ((0 : E), v) p hr]
      simp [PressureStream.weightedSource, slowLift, (show (∫ r in lo..hi, r * f (r, p.2.1)) = 0 by
          change (∫ r in lo..hi, PressureStream.weightedSource f (r, p.2.1)) = 0
          rw [radial_integral_eq_interval (PressureStream.weightedSource_contDiff hf).continuous
            (PressureStream.weightedSource_supported hs)]
          exact hm p.2.1)]) hlo horder hp v hf hs hm p hr,
      scaledPrimitive_eq_integral _ (hlo.trans_le hr).ne']
    have hi : (∫ r in (0 : ℝ)..lo, r * f (r, p.2.1)) +
        (∫ r in lo..p.1, r * f (r, p.2.1)) = (∫ r in (0 : ℝ)..p.1, r * f (r, p.2.1)) :=
      intervalIntegral.integral_add_adjacent_intervals
      ((continuous_id.mul hc).intervalIntegrable 0 lo)
      ((continuous_id.mul hc).intervalIntegrable lo p.1)
    rw [(show (∫ r in (0 : ℝ)..lo, r * f (r, p.2.1)) = 0 by
        calc
          _ = ∫ _r in (0 : ℝ)..lo, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro r hri
            dsimp
            rw [hA _ ((by simpa [uIcc_of_le hlo.le] using hri : r ∈ Icc 0 lo).2 : r ≤ lo), mul_zero]
          _ = 0 := by simp), zero_add] at hi
    rw [hi]
  · rw [TransportPrimitive.radial_zero_of_lt
      (PressureStream.streamPotential_supported hlo horder hp ((0 : E), v)
        (slowLift_contDiff hf) (slowLift_supported hs)) (lt_of_not_ge hr),
      (fun {l r : ℝ} (hl : 0 ≤ l) {f : ℝ → ℝ}
      (hf : ∀ x, x ≤ l → f x = 0) (hr : r ≤ l) ↦ show scaledPrimitive f r = 0 by
          unfold scaledPrimitive
          rw [(show (∫ t in (0 : ℝ)..1, t * f (r * t)) = 0 by
              calc
                _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
                  apply intervalIntegral.integral_congr
                  intro t ht
                  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
                  dsimp
                  rw [hf _ ((mul_le_mul_of_nonneg_right hr ht'.1).trans
                      (mul_le_of_le_one_right hl ht'.2) : r * t ≤ l), mul_zero]
                _ = 0 := by simp), mul_zero]) hlo.le hA (lt_of_not_ge hr).le]

theorem slow_streamPotential_congr_slice lo hi power M v
    {f g} (p : PressureStream.Lift E) (he : ∀ r, f (r, p.2.1) = g (r, p.2.1)) :
    PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
      PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift g) p := by
  simp [PressureStream.streamPotential, PressureStream.divideRadius, RadialPullback.physicalCompact,
    RadialPullback.pullback, TransportPrimitive.compactIntegral, TransportPrimitive.pastIntegral,
    TransportPrimitive.totalIntegral, RadialPullback.normalizeSource,
    RadialPullback.liftChart, PressureStream.weightedSource, slowLift, he]

/-- Only the radial slice is needed for this identity; no extension of the
slow data outside its open physical domain is assumed. -/
theorem slow_streamPotential_eq_scaledPrimitive_slice {lo hi power M}
    (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) v
    f (p : PressureStream.Lift E)
    (hf : ContDiff ℝ ∞ (fun r => f (r, p.2.1)))
    (hs : support (fun r => f (r, p.2.1)) ⊆ Icc lo hi)
    (hm : (∫ r, r * f (r, p.2.1)) = 0) :
    PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
      scaledPrimitive (fun r => f (r, p.2.1)) p.1 := by
  let g : ℝ × E → ℝ := fun z => f (z.1, p.2.1)
  rw [slow_streamPotential_congr_slice lo hi power M v (f := f) (g := g) p (fun _ => rfl)]
  exact slow_streamPotential_eq_scaledPrimitive hlo horder hp v (hf.comp contDiff_fst : ContDiff ℝ ∞ g) (fun z hz => hs hz : RadialAlias.RadiallySupported lo hi g) (fun _ => hm) p

end ExactPrimitive

section ActualChartStream

end ActualChartStream

section LocalSlowStream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local differentiability hypothesis suffices for the true slow axial
identity; the source need only be smooth along its radial slice. -/
theorem slow_streamGamma_eq_desired_slice {lo hi power M}
    (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) v
    f (p : PressureStream.Lift E)
    (hf : ContDiff ℝ ∞ (fun r => f (r, p.2.1)))
    (hs : support (fun r => f (r, p.2.1)) ⊆ Icc lo hi)
    (hm : (∫ r, r * f (r, p.2.1)) = 0)
    (hΨ : DifferentiableAt ℝ (PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f)) p) :
    PressureStream.streamGamma (PressureStream.physicalSpeed power M) ((0 : E), v)
      (PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f)) p = f (p.1, p.2.1) := by
  let g : ℝ × E → ℝ := fun z => f (z.1, p.2.1)
  have hg : ContDiff ℝ ∞ g := hf.comp contDiff_fst
  have hgs : RadialAlias.RadiallySupported lo hi g := fun z hz => hs hz
  let u := PressureStream.radialVector (PressureStream.physicalSpeed power M) ((0 : E), v) p
  calc
    _ = PressureStream.streamGamma (PressureStream.physicalSpeed power M) ((0 : E), v)
        (PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift g)) p := by
      unfold PressureStream.streamGamma PressureStream.graphDr PressureStream.divideRadius
      rw [((fun {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
            {f g : D → ℝ} {x : D} v (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
            (he : ∀ t : ℝ, f (x + t • v) = g (x + t • v)) ↦ show fderiv ℝ f x v = fderiv ℝ g x v by
            have hc : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
              simpa [one_smul, zero_add, id_eq] using
                (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
            have hfc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
            rw [(funext he : f ∘ (fun t => x + t • v) = g ∘ (fun t => x + t • v))] at hfc
            exact hfc.unique (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp))) u hΨ ((PressureStream.streamPotential_contDiff (M := M) hlo horder hp ((0 : E), v)
                (slowLift_contDiff hg) (slowLift_supported hgs)).differentiable (by simp) p) (fun t => by
          apply slow_streamPotential_congr_slice lo hi power M v (f := f) (g := g) (p + t • u)
          intro r
          simp [g, u, PressureStream.radialVector])), (slow_streamPotential_congr_slice lo hi power M v (f := f) (g := g) p (fun r => rfl))]
    _ = f (p.1, p.2.1) := ((fun {a b d M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
        v {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
        (hs : RadialAlias.RadiallySupported a b f) (hm : ∀ s, (∫ r, r * f (r, s)) = 0)
        p ↦ show PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : E), v)
          (PressureStream.streamPotential d a b M ((0 : E), v) (slowLift f)) p = slowLift f p by
        rw [PressureStream.streamGamma_eq_desired_sub_alias_global ha hab hd ((0 : E), v)
          (slowLift_contDiff hf) (slowLift_supported hs)]
        have he : PressureStream.weightedSource (slowLift f) =
            slowLift (PressureStream.weightedSource f) := rfl
        rw [he, (fun {a b d M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
            v {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
            (hs : RadialAlias.RadiallySupported a b f) (hm : ∀ s, (∫ r, f (r, s)) = 0)
            p ↦ show RadialPullback.physicalAlias d a b M ((0 : E), v) (slowLift f) p = 0 by
            by_cases hp : a ≤ p.1
            · rw [RadialPullback.physicalAlias_eq_cutoff_derivative_global ha hab hd]
              change deriv (RadialPullback.physicalCutoff d a b) p.1 •
                PressureStream.physicalTotal d a M ((0 : E), v) (slowLift f) p = 0
              rw [(fun {a b d M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
                v {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
                (hs : RadialAlias.RadiallySupported a b f) p (hp : a ≤ p.1) ↦ show PressureStream.physicalTotal d a M ((0 : E), v) (slowLift f) p =
                  ∫ r, f (r, p.2.1) by
                  rw [PressureStream.physicalTotal_eq_integral ha hab hd ((0 : E), v)
                    (slowLift_contDiff hf) (slowLift_supported hs) p hp]
                  simpa [slowLift] using radial_integral_eq_interval hf.continuous hs p.2.1) ha hab hd v hf hs p hp, hm, smul_zero]
            · exact TransportPrimitive.radial_zero_of_lt
                (RadialPullback.physicalAlias_supported ha hab hd M ((0 : E), v) (slowLift f))
                (lt_of_not_ge hp)) ha hab hd v (PressureStream.weightedSource_contDiff hf)
          (PressureStream.weightedSource_supported hs) hm, zero_div, sub_zero]) (M := M) hlo horder hp v hg hgs (fun _ => hm) p)

end LocalSlowStream

section ActualChartIdentities

end ActualChartIdentities

section AllVelocityClasses

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end AllVelocityClasses

end NavierStokes.MeanRankUpdate
