module

public import NavierStokes.FiveRowRank
public import NavierStokes.PositiveAxisSystem
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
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
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import NavierStokes.ProfileHistories
open Nat

@[expose] public section

/-!
# Actual five-row repair at positive slow order

Only the order-n entries of the histories are changed. Endpoint extraction
proves that all five actual moment increments are linear, including pressure
with the known previous-order radial residual retained.
-/

noncomputable section

open Set Function MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokes.PositiveOrderMoments
open scoped BigOperators ContDiff

abbrev Profile := ℝ → ℝ
abbrev History := ℕ → Profile
abbrev Debt := Fin 5 → ℝ

noncomputable def cauchy (n : ℕ) (u v : History) (R : ℝ) : ℝ :=
  PositiveAxisSystem.convolution n (fun i j => u i R * v j R)

noncomputable def increment (u : History) (n : ℕ) (du : Profile) : History :=
  update u n (fun R => u n R + du R)

theorem increment_lower u {n j} du (hj : j < n) :
    increment u n du j = u j := update_of_ne (Nat.ne_of_lt hj) _ _

/-- The actual R-pressure equation: Ω is the fixed order-(n-1) source. -/
noncomputable def pressureGradient (n : ℕ) (e : History) (omega : Profile) (R : ℝ) : ℝ :=
  (cauchy n e e R - omega R) / R


/-- The five densities in (23), in the order printed there. -/
noncomputable def rowDensity (n : ℕ) (u e : History) (omega : Profile) (R : ℝ) : Debt :=
  ![R * u n R, R ^ 2 * e n R, pressureGradient n e omega R,
    R ^ 2 * cauchy n u e R,
    R * cauchy n u u R - R ^ 2 / 2 * pressureGradient n e omega R]

noncomputable def positiveIntegral (f : Profile) : ℝ := ∫ R in Ioi (0 : ℝ), f R

noncomputable def moments (n : ℕ) (u e : History) (omega : Profile) : Debt :=
  fun i => positiveIntegral (rowDensity n u e omega · i)

noncomputable def linearDensity (u₀ e₀ du de : Profile) (R : ℝ) : Debt :=
  ![R * du R, R ^ 2 * de R, 2 * e₀ R * de R / R,
    R ^ 2 * (u₀ R * de R + du R * e₀ R),
    2 * R * u₀ R * du R - R * e₀ R * de R]

noncomputable def weightedDensity (lam A : ℝ) (du de : Profile) (R : ℝ) : Debt :=
  ![R * du R, R ^ 2 * de R, (2 * A) * (R ^ (-2 - 2 * lam) * de R),
    A * (R ^ (1 - 2 * lam) * du R), (-A) * (R ^ (-2 * lam) * de R)]

/-- Axial target moments: physical mass and angular transport. -/
noncomputable def axialDebt (A : ℝ) (d : Debt) : Fin 2 → ℝ := ![d 0, d 3 / A]

/-- Angular target moments: angular mass, pressure, and axial transport. -/
noncomputable def angularDebt (A : ℝ) (d : Debt) : Fin 3 → ℝ :=
  ![d 1, d 2 / (2 * A), -(d 4) / A]

noncomputable def repairU (lam A a b : ℝ) (d : Debt) : Profile :=
  LocalizedMomentRepair.repair (FiveRowRank.axialPowers lam)
    (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b) (axialDebt A d)

noncomputable def repairE (lam A a b : ℝ) (d : Debt) : Profile :=
  LocalizedMomentRepair.repair (FiveRowRank.angularPowers lam)
    (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b) (angularDebt A d)

theorem repairU_tsupport lam A a b d (hab : a < b) :
    tsupport (repairU lam A a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (FiveRowRank.cell_lower_lt_upper a b hab)).trans (FiveRowRank.cell_union_subset a b hab)

theorem repairE_tsupport lam A a b d (hab : a < b) :
    tsupport (repairE lam A a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (FiveRowRank.cell_lower_lt_upper a b hab)).trans (FiveRowRank.cell_union_subset a b hab)

theorem repairU_power_integrable (lam A a b p : ℝ) d (ha : 0 < a) (hab : a < b) :
    Integrable (fun R => R ^ p * repairU lam A a b d R) := FiveRowRank.integrable_power_mul_of_patch p a b _ ha ((LocalizedMomentRepair.repair_contDiff _ _ _ _ : ContDiff ℝ ∞ (repairU lam A a b d))).continuous
    (subset_closure.trans (repairU_tsupport lam A a b d hab))

theorem repairE_power_integrable (lam A a b p : ℝ) d (ha : 0 < a) (hab : a < b) :
    Integrable (fun R => R ^ p * repairE lam A a b d R) := FiveRowRank.integrable_power_mul_of_patch p a b _ ha ((LocalizedMomentRepair.repair_contDiff _ _ _ _ : ContDiff ℝ ∞ (repairE lam A a b d))).continuous
    (subset_closure.trans (repairE_tsupport lam A a b d hab))

attribute [local simp] weightedDensity

attribute [local simp] linearDensity

/-- Exact affine change of all five actual positive-radius integrals. -/
theorem moments_repair lam A a b d {n} (hn : 0 < n)
    u e omega (hlam : 0 < lam) (hA : A ≠ 0)
    (ha : 0 < a) (hab : a < b)
    (hu : ∀ R ∈ Ioo a b, u 0 R = 0)
    (he : ∀ R ∈ Ioo a b, e 0 R = FiveRowRank.background lam A R)
    (hint : ∀ i, IntegrableOn (rowDensity n u e omega · i) (Ioi 0)) :
    moments n (increment u n (repairU lam A a b d))
      (increment e n (repairE lam A a b d)) omega = moments n u e omega + d := by
  have hdu := subset_closure.trans (repairU_tsupport lam A a b d hab)
  have hde := subset_closure.trans (repairE_tsupport lam A a b d hab)
  ext i
  have hf : (fun R => rowDensity n (increment u n (repairU lam A a b d))
      (increment e n (repairE lam A a b d)) omega R i) =
      (fun R => rowDensity n u e omega R i +
        weightedDensity lam A (repairU lam A a b d) (repairE lam A a b d) R i) := by
    funext R
    rw [(fun {n : ℕ} hn (u e : History) (omega du de : Profile)
      R ↦ show rowDensity n (increment u n du) (increment e n de) omega R =
        rowDensity n u e omega R + linearDensity (u 0) (e 0) du de R by
        ext i
        fin_cases i <;>
          simp only [rowDensity, pressureGradient, (fun {n : ℕ} hn (u v : History) (du dv : Profile) R ↦ show cauchy n (increment u n du) (increment v n dv) R =
              cauchy n u v R + u 0 R * dv R + du R * v 0 R by
              unfold cauchy
              rw [PositiveAxisSystem.convolution_split hn, PositiveAxisSystem.convolution_split hn, (show PositiveAxisSystem.lowerConvolution n
                  (fun i j => increment u n du i R * increment v n dv j R) =
                  PositiveAxisSystem.lowerConvolution n (fun i j => u i R * v j R) by
                  apply PositiveAxisSystem.lowerConvolution_congr
                  intro i hi j hj
                  rw [increment_lower u du hi, increment_lower v dv hj])]
              rw [increment_lower u du hn, increment_lower v dv hn]
              simp only [increment, update_self]
              ring) hn, Pi.add_apply] <;>
          simp [increment, update_self]
        all_goals try ring1
        by_cases hR : R = 0
        · simp [hR]
        · field_simp
          ring) hn, (fun (lam A a b : ℝ) (ha : 0 < a)
      (u₀ e₀ du de : Profile)
      (hu : ∀ R ∈ Ioo a b, u₀ R = 0)
      (he : ∀ R ∈ Ioo a b, e₀ R = FiveRowRank.background lam A R)
      (hdu : support du ⊆ Ioo a b) (hde : support de ⊆ Ioo a b) R ↦ show linearDensity u₀ e₀ du de R = weightedDensity lam A du de R by
        by_cases hR : R ∈ Ioo a b
        · have hp : 0 < R := ha.trans hR.1
          ext i
          fin_cases i <;> simp [hu R hR, he R hR]
          · grind [FiveRowRank.pressure_weight lam A R hp, FiveRowRank.pressure_weight]
          · grind [FiveRowRank.angular_weight lam A R hp, FiveRowRank.angular_weight]
          · have hw := FiveRowRank.axial_weight lam A R hp
            rw [(show R * FiveRowRank.background lam A R = A * R ^ (-2 * lam) by linarith)]
            ring_nf
        · have hd : du R = 0 := by
              by_contra h
              exact hR (hdu h)
          simp [hd, (show de R = 0 by
              by_contra h
              exact hR (hde h))]) lam A a b ha _ _ _ _ hu he hdu hde]
    rfl
  change positiveIntegral _ = positiveIntegral _ + d i
  unfold positiveIntegral
  have weightedDensity_integrable (lam A a b : ℝ) (d : Debt) (ha : 0 < a) (hab : a < b)
      (i : Fin 5) :
      Integrable (weightedDensity lam A (repairU lam A a b d) (repairE lam A a b d) · i) := by
    fin_cases i
    · simpa using repairU_power_integrable lam A a b 1 d ha hab
    · simpa using repairE_power_integrable lam A a b 2 d ha hab
    · exact (repairE_power_integrable lam A a b (-2 - 2 * lam) d ha hab).const_mul (2 * A)
    · exact (repairU_power_integrable lam A a b (1 - 2 * lam) d ha hab).const_mul A
    · exact (repairE_power_integrable lam A a b (-2 * lam) d ha hab).const_mul (-A)
  rw [hf, integral_add (hint i) (weightedDensity_integrable lam A a b d ha hab i).integrableOn]
  change _ + positiveIntegral _ = _ + d i
  rw [(fun (lam A a b : ℝ) d (hlam : 0 < lam)
      (hA : A ≠ 0) (ha : 0 < a) (hab : a < b) i ↦ show positiveIntegral (weightedDensity lam A (repairU lam A a b d) (repairE lam A a b d) · i) = d i by
      rw [(fun {f : Profile} (hf : ∀ R ≤ 0, f R = 0) ↦ show positiveIntegral f = ∫ R, f R by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro R hR
          exact hf R (le_of_not_gt hR)) (by
        intro R hR
        fin_cases i <;> simp [(show repairU lam A a b d R = 0 by
            by_contra h
            exact (not_lt_of_ge hR) (ha.trans ((subset_closure.trans (repairU_tsupport lam A a b d hab)) h).1)), (show repairE lam A a b d R = 0 by
            by_contra h
            exact (not_lt_of_ge hR) (ha.trans ((subset_closure.trans (repairE_tsupport lam A a b d hab)) h).1))])]
      have repairU_moment (lam A a b : ℝ) (d : Debt) (hlam : 0 < lam) (ha : 0 < a)
          (hab : a < b) (i : Fin 2) :
          (∫ R, R ^ FiveRowRank.axialPowers lam i * repairU lam A a b d R) = axialDebt A d i := LocalizedMomentRepair.repair_exact _ _ _ _ (FiveRowRank.axialPowers_injective lam hlam)
          (FiveRowRank.cell_positive a b ha hab) (FiveRowRank.cell_lower_lt_upper a b hab)
          (FiveRowRank.cell_separated a b hab) i
      have hu := repairU_moment lam A a b d hlam ha hab
      have repairE_moment (lam A a b : ℝ) (d : Debt) (hlam : 0 < lam) (ha : 0 < a)
          (hab : a < b) (i : Fin 3) :
          (∫ R, R ^ FiveRowRank.angularPowers lam i * repairE lam A a b d R) = angularDebt A d i := LocalizedMomentRepair.repair_exact _ _ _ _ (FiveRowRank.angularPowers_injective lam hlam)
          (FiveRowRank.cell_positive a b ha hab) (FiveRowRank.cell_lower_lt_upper a b hab)
          (FiveRowRank.cell_separated a b hab) i
      have he := repairE_moment lam A a b d hlam ha hab
      fin_cases i
      · simpa [FiveRowRank.axialPowers, axialDebt] using hu 0
      · simpa [FiveRowRank.angularPowers, angularDebt] using he 0
      · change (∫ R, (2 * A) * (R ^ (-2 - 2 * lam) * repairE lam A a b d R)) = d 2
        rw [integral_const_mul]
        have hm := he 1
        simp [FiveRowRank.angularPowers, angularDebt] at hm
        rw [hm]
        field_simp
      · change (∫ R, A * (R ^ (1 - 2 * lam) * repairU lam A a b d R)) = d 3
        rw [integral_const_mul]
        have hm := hu 1
        simp [FiveRowRank.axialPowers, axialDebt] at hm
        rw [hm]
        field_simp
      · change (∫ R, (-A) * (R ^ (-2 * lam) * repairE lam A a b d R)) = d 4
        rw [integral_const_mul]
        have hm : (∫ R, R ^ (-2 * lam) * repairE lam A a b d R) = -(d 4) / A := he 2
        rw [hm]
        field_simp) lam A a b d hlam hA ha hab i]

section SmoothParameters

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem axialDebt_contDiffOn {S} {A} {d : P → Debt}
    (hA : ContDiffOn ℝ ∞ A S) (hd : ContDiffOn ℝ ∞ d S) (hAn : ∀ p ∈ S, A p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => axialDebt (A p) (d p)) S := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact contDiffOn_pi.1 hd 0
  · exact (contDiffOn_pi.1 hd 3).div hA hAn

theorem angularDebt_contDiffOn {S} {A} {d : P → Debt}
    (hA : ContDiffOn ℝ ∞ A S) (hd : ContDiffOn ℝ ∞ d S) (hAn : ∀ p ∈ S, A p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => angularDebt (A p) (d p)) S := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact contDiffOn_pi.1 hd 1
  · exact (contDiffOn_pi.1 hd 2).div (contDiffOn_const.mul hA)
      (fun p hp => mul_ne_zero (by norm_num) (hAn p hp))
  · exact (contDiffOn_pi.1 hd 4).neg.div hA hAn

theorem repairU_joint_contDiffOn lam a b {S} {A} {d : P → Debt}
    (hA : ContDiffOn ℝ ∞ A S) (hd : ContDiffOn ℝ ∞ d S) (hAn : ∀ p ∈ S, A p ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => repairU lam (A z.1) a b (d z.1) z.2) (S ×ˢ univ) :=
  FiveRowRank.repair_joint_contDiffOn (E := P) (n := 2)
    (FiveRowRank.axialPowers lam) (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b)
    (S := S) (d := fun p => axialDebt (A p) (d p)) (axialDebt_contDiffOn hA hd hAn)

theorem repairE_joint_contDiffOn lam a b {S} {A} {d : P → Debt}
    (hA : ContDiffOn ℝ ∞ A S) (hd : ContDiffOn ℝ ∞ d S) (hAn : ∀ p ∈ S, A p ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => repairE lam (A z.1) a b (d z.1) z.2) (S ×ˢ univ) :=
  FiveRowRank.repair_joint_contDiffOn (E := P) (n := 3)
    (FiveRowRank.angularPowers lam) (FiveRowRank.cellLower a b) (FiveRowRank.cellUpper a b)
    (S := S) (d := fun p => angularDebt (A p) (d p)) (angularDebt_contDiffOn hA hd hAn)

end SmoothParameters


section PhysicalHistories

abbrev JointProfile := ℝ × ℝ → ℝ
abbrev JointHistory := ℕ → JointProfile

noncomputable def slice (f : JointHistory) (eta : ℝ) : History := fun j R => f j (R, eta)

/-- Compact positive-radius sources identify the actual primitive with the
positive-radius total integral, without imposing values at negative radii. -/
theorem positiveIntegral_eq_primitive {f} {B R} (hB : 0 ≤ B) (hR : B ≤ R)
    (hf : ∀ t, B ≤ t → f t = 0) : positiveIntegral f = ∫ t in (0 : ℝ)..R, f t := by
  rw [intervalIntegral.integral_of_le (hB.trans hR)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro t ht
    exact ht.1
  · grind [le_of_not_gt]

noncomputable def jointPressureGradient (n : ℕ) (e : JointHistory) (omega : JointProfile)
    (w : ℝ × ℝ) : ℝ := pressureGradient n (slice e w.2) (fun R => omega (R, w.2)) w.1

/-- Pressure is recomputed from its actual radial gradient, with zero axis datum. -/
noncomputable def pressureHistory (n : ℕ) (e : JointHistory) (omega : JointProfile) : JointProfile :=
  ProfileHistories.primitive (jointPressureGradient n e omega)

noncomputable def weightedAxial (u : JointProfile) (w : ℝ × ℝ) : ℝ := w.1 * u w

noncomputable def massHistory (u : JointProfile) : JointProfile :=
  ProfileHistories.primitive (weightedAxial u)

noncomputable def parameterMassHistory (u : JointProfile) : JointProfile :=
  ProfileHistories.primitive (ProfileHistories.parameterPartial (weightedAxial u))

/-- The R-coordinate version of (21), with both histories given by actual integrals. -/
noncomputable def fluxHistory (h lam : ℝ) (u : JointProfile) (w : ℝ × ℝ) : ℝ :=
  (w.2 * w.1 ^ 2 * u w - 2 * w.2 * (PositiveAxisSystem.dScale h + lam) * massHistory u w -
    PositiveAxisSystem.edge w.2 * parameterMassHistory u w) / PositiveAxisSystem.ell h w.2

noncomputable def radialZ (h power : ℝ) (u : JointProfile) (w : ℝ × ℝ) : ℝ :=
  (2 * w.2 * power * u w + PositiveAxisSystem.edge w.2 * ProfileHistories.parameterPartial u w -
    w.2 * w.1 * ProfileHistories.radialPartial u w) / PositiveAxisSystem.ell h w.2

/-- Open parameter domains retain all radial histories while keeping the
original parameter domain; no extension across its endpoints is needed. -/
noncomputable def parameterDomain (S : Set ℝ) (hS : IsOpen S) : ProfileHistories.RadialDomain where
  carrier := univ ×ˢ S
  isOpen := isOpen_univ.prod hS
  scale_mem := by intro p hp t ht; exact ⟨mem_univ _, hp.2⟩

/-- The pressure reconstruction needs smoothness only on the working
parameter domain. -/
theorem pressureHistory_contDiffOn {S} (hS : IsOpen S)
    {n} {e} {omega}
    (hq : ContDiffOn ℝ ∞ (jointPressureGradient n e omega) (univ ×ˢ S)) :
    ContDiffOn ℝ ∞ (pressureHistory n e omega) (univ ×ˢ S) :=
  ProfileHistories.primitive_smooth (parameterDomain S hS) hq

theorem pressureHistory_exterior_on {S : Set ℝ} {n}
    {u e} {omega} {B} (hB : 0 ≤ B)
    (hs : ∀ eta ∈ S, ∀ R, B ≤ R → jointPressureGradient n e omega (R, eta) = 0)
    (hm : ∀ eta ∈ S, moments n (slice u eta) (slice e eta) (fun R => omega (R, eta)) = 0)
    {R eta} (hR : B ≤ R) (heta : eta ∈ S) : pressureHistory n e omega (R, eta) = 0 := by
  rw [pressureHistory, ProfileHistories.primitive,
    ← positiveIntegral_eq_primitive hB hR (hs eta heta)]
  exact congrFun (hm eta heta) 2

theorem weightedAxial_parameterPartial_on {S} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S))
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    ProfileHistories.parameterPartial (weightedAxial u) w =
      w.1 * ProfileHistories.parameterPartial u w := (ProfileHistories.parameterPartial_hasDerivAt (parameterDomain S hS)
      (contDiffOn_fst.mul hu) (p := w) ⟨mem_univ _, hw⟩).unique ((ProfileHistories.parameterPartial_hasDerivAt (parameterDomain S hS)
      hu (p := w) ⟨mem_univ _, hw⟩).const_mul w.1)

theorem massHistory_parameterPartial_on {S} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S))
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    ProfileHistories.parameterPartial (massHistory u) w = parameterMassHistory u w :=
  ProfileHistories.parameterPartial_primitive (parameterDomain S hS)
    (contDiffOn_fst.mul hu) ⟨mem_univ _, hw⟩

/-- The actual radial divergence equation holds on an open parameter domain,
without any smooth extension past that domain. -/
theorem fluxHistory_hasDerivAt_on h lam {S} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S))
    {w} (hw : w.2 ∈ S) :
    HasDerivAt (fun R => fluxHistory h lam u (R, w.2))
      (-w.1 * radialZ h (-PositiveAxisSystem.a h + lam) u w) w.1 := by
  have huw : ContDiffOn ℝ ∞ (weightedAxial u) (univ ×ˢ S) := contDiffOn_fst.mul hu
  have he := ((((((hasDerivAt_id w.1).fun_pow 2).fun_mul (ProfileHistories.radialPartial_hasDerivAt (parameterDomain S hS) hu (p := w) ⟨mem_univ _, hw⟩)).const_mul w.2).sub
      ((ProfileHistories.primitive_hasDerivAt (parameterDomain S hS)
          huw (p := w) ⟨mem_univ _, hw⟩).const_mul (2 * w.2 * (PositiveAxisSystem.dScale h + lam)))).sub
        ((ProfileHistories.primitive_hasDerivAt (parameterDomain S hS)
            (ProfileHistories.parameterPartial_smooth (parameterDomain S hS) huw)
            (p := w) ⟨mem_univ _, hw⟩).const_mul (PositiveAxisSystem.edge w.2))).div_const (PositiveAxisSystem.ell h w.2)
  rw [weightedAxial_parameterPartial_on hS hu hw] at he
  convert! he using 1
  · funext R
    simp [fluxHistory, massHistory, parameterMassHistory]
    ring
  · grind [weightedAxial, radialZ, PositiveAxisSystem.a, PositiveAxisSystem.dScale, id_eq]

theorem fluxHistory_exterior_on h lam {S} (hS : IsOpen S)
    {u : JointProfile} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ S)) {B}
    (hB : 0 ≤ B) (hs : ∀ eta ∈ S, ∀ R, B ≤ R → u (R, eta) = 0)
    (hm : ∀ eta ∈ S, positiveIntegral (fun R => R * u (R, eta)) = 0)
    {R eta} (hR : B ≤ R) (heta : eta ∈ S) : fluxHistory h lam u (R, eta) = 0 := by
  have hA : ∀ z ∈ S, massHistory u (R, z) = 0 := by
    intro z hz
    rw [massHistory, ProfileHistories.primitive,
      ← positiveIntegral_eq_primitive hB hR (fun t ht => by
        change t * u (t, z) = 0
        rw [hs z hz t ht, mul_zero])]
    exact hm z hz
  simp [fluxHistory, hs eta heta R hR, hA eta heta, (show parameterMassHistory u (R, eta) = 0 by
      rw [← massHistory_parameterPartial_on hS hu heta]
      exact (ProfileHistories.parameterPartial_hasDerivAt (parameterDomain S hS)
          (ProfileHistories.primitive_smooth (parameterDomain S hS) (contDiffOn_fst.mul hu))
          (show (R, eta) ∈ univ ×ˢ S from ⟨mem_univ _, heta⟩)).unique ((hasDerivAt_const eta 0).congr_of_eventuallyEq (show (fun z => massHistory u (R, z)) =ᶠ[nhds eta] fun _ => (0 : ℝ) by filter_upwards [hS.mem_nhds heta] with z hz using hA z hz)))]

noncomputable def jointRowDensity (n : ℕ) (u e : JointHistory) (omega : JointProfile)
    (w : ℝ × ℝ) : Debt := rowDensity n (slice u w.2) (slice e w.2) (fun R => omega (R, w.2)) w.1

theorem cauchy_eq_zero_of_left n u v R
    (hu : ∀ j, j ≤ n → u j R = 0) : cauchy n u v R = 0 := by
  unfold cauchy PositiveAxisSystem.convolution
  apply Finset.sum_eq_zero
  intro j hj
  change u j R * v (n - j) R = 0
  rw [hu j (le_of_lt_succ (Finset.mem_range.1 hj)), zero_mul]

theorem cauchy_self_eq_zero_of_positive {n} (hn : 0 < n) e R
    (he : ∀ j, 0 < j → j ≤ n → e j R = 0) : cauchy n e e R = 0 := by
  unfold cauchy PositiveAxisSystem.convolution
  apply Finset.sum_eq_zero
  intro j hj
  change e j R * e (n - j) R = 0
  by_cases hj0 : j = 0
  · subst j
    simp [Nat.sub_zero, he n hn le_rfl, mul_zero]
  · grind [zero_mul, Nat.pos_of_ne_zero, le_of_lt_succ, Finset.mem_range]

theorem jointCauchy_contDiffOn {S} {n} {u v}
    (hu : ∀ j, j ≤ n → ContDiffOn ℝ ∞ (u j) S)
    (hv : ∀ j, j ≤ n → ContDiffOn ℝ ∞ (v j) S) :
    ContDiffOn ℝ ∞ (fun w => cauchy n (slice u w.2) (slice v w.2) w.1) S := by
  change ContDiffOn ℝ ∞ (fun w => ∑ j ∈ Finset.range (n + 1), u j w * v (n - j) w) S
  apply ContDiffOn.sum
  intro j hj
  exact (hu j (le_of_lt_succ (Finset.mem_range.1 hj))).mul (hv (n - j) (sub_le _ _))

theorem jointRowDensity_contDiffOn {S} {n}
    {u e} {omega}
    (hu : ∀ j, j ≤ n → ContDiffOn ℝ ∞ (u j) S)
    (he : ∀ j, j ≤ n → ContDiffOn ℝ ∞ (e j) S)
    (hq : ContDiffOn ℝ ∞ (jointPressureGradient n e omega) S) i :
    ContDiffOn ℝ ∞ (jointRowDensity n u e omega · i) S := by
  fin_cases i
  · exact contDiffOn_fst.mul (hu n le_rfl)
  · exact (contDiffOn_fst.pow 2).mul (he n le_rfl)
  · exact hq
  · exact (contDiffOn_fst.pow 2).mul (jointCauchy_contDiffOn hu he)
  · exact (contDiffOn_fst.mul (jointCauchy_contDiffOn hu hu)).sub
      (((contDiffOn_fst.pow 2).div_const 2).mul hq)

/-- The order-zero angular tail need not be compact: every summand of the
positive-order self-convolution contains a strictly positive index. -/
theorem jointRowDensity_exterior {n} (hn : 0 < n) u e omega
    w (hu : ∀ j, j ≤ n → u j w = 0)
    (he : ∀ j, 0 < j → j ≤ n → e j w = 0) (hw : omega w = 0) :
    jointRowDensity n u e omega w = 0 := by
  ext i
  fin_cases i <;> simp [jointRowDensity, rowDensity, pressureGradient, (cauchy_eq_zero_of_left n (slice u w.2) (slice e w.2) w.1 hu), (cauchy_eq_zero_of_left n (slice u w.2) (slice u w.2) w.1 hu), (cauchy_self_eq_zero_of_positive hn (slice e w.2) w.1 he),
    slice, hu n le_rfl, he n hn le_rfl, hw]

/-- A single explicit smooth family repairs all five rows on the parameter
domain. Its debts are the actual finite-profile integrals; only order n is
changed, and the known Ω term remains untouched. -/
theorem exists_parameterized_exact_repair lam a b (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) {S} (hS : IsOpen S)
    {n} (hn : 0 < n) u e omega A
    (hA : ContDiffOn ℝ ∞ A S) (hAn : ∀ eta ∈ S, A eta ≠ 0)
    (hU₀ : ∀ eta ∈ S, ∀ R ∈ Ioo a b, u 0 (R, eta) = 0)
    (hE₀ : ∀ eta ∈ S, ∀ R ∈ Ioo a b, e 0 (R, eta) = FiveRowRank.background lam (A eta) R)
    (hd : ∀ i, ContDiffOn ℝ ∞ (jointRowDensity n u e omega · i) (univ ×ˢ S))
    {B} (hB : 0 ≤ B)
    (hs : ∀ eta ∈ S, ∀ R, B ≤ R → jointRowDensity n u e omega (R, eta) = 0) :
    ∃ du de : JointProfile,
      ContDiffOn ℝ ∞ du (univ ×ˢ S) ∧ ContDiffOn ℝ ∞ de (univ ×ˢ S) ∧
      (∀ eta, tsupport (fun R => du (R, eta)) ⊆ Ioo a b) ∧
      (∀ eta, tsupport (fun R => de (R, eta)) ⊆ Ioo a b) ∧
      ∀ eta ∈ S, moments n (increment (slice u eta) n (fun R => du (R, eta)))
        (increment (slice e eta) n (fun R => de (R, eta))) (fun R => omega (R, eta)) = 0 := by
  let debt : ℝ → Debt := fun eta => -moments n (slice u eta) (slice e eta) (fun R => omega (R, eta))
  let du : JointProfile := fun w => repairU lam (A w.2) a b (debt w.2) w.1
  let de : JointProfile := fun w => repairE lam (A w.2) a b (debt w.2) w.1
  have hE : ContDiffOn ℝ ∞ debt S :=
    ((fun {S : Set ℝ} hS {n : ℕ}
      {u e : JointHistory} {omega : JointProfile}
      (hd : ∀ i, ContDiffOn ℝ ∞ (jointRowDensity n u e omega · i) (univ ×ˢ S))
      {B : ℝ} (hB : 0 ≤ B)
      (hs : ∀ eta ∈ S, ∀ R, B ≤ R → jointRowDensity n u e omega (R, eta) = 0) ↦ show ContDiffOn ℝ ∞ (fun eta => moments n (slice u eta) (slice e eta) (fun R => omega (R, eta))) S by
        apply contDiffOn_pi.2
        intro i
        exact (fun {S : Set ℝ} hS {F : JointProfile}
            (hF : ContDiffOn ℝ ∞ F (univ ×ˢ S)) {B : ℝ} (hB : 0 ≤ B)
            (hs : ∀ eta ∈ S, ∀ R, B ≤ R → F (R, eta) = 0) ↦ show ContDiffOn ℝ ∞ (fun eta => positiveIntegral (fun R => F (R, eta))) S by
            apply ((ProfileHistories.primitive_smooth (parameterDomain S hS) hF).comp (contDiffOn_const.prodMk contDiffOn_id) (fun eta hC => ⟨mem_univ _, hC⟩) : ContDiffOn ℝ ∞ (fun eta => ProfileHistories.primitive F (B, eta)) S).congr
            intro eta hC
            exact positiveIntegral_eq_primitive hB le_rfl (hs eta hC)) hS (hd i) hB
          (fun eta hC R hR => congrFun (hs eta hC R hR) i)) (S := S) (n := n) (u := u) (e := e) (omega := omega) hS hd hB hs).neg
  have hG : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => (w.2, w.1)) (univ ×ˢ S) :=
    contDiffOn_snd.prodMk contDiffOn_fst
  have hD : MapsTo (fun w : ℝ × ℝ => (w.2, w.1)) (univ ×ˢ S) (S ×ˢ univ) :=
    fun w hw => ⟨hw.2, mem_univ _⟩
  refine ⟨du, de, ((repairU_joint_contDiffOn (P := ℝ) lam a b (S := S) (A := A) (d := debt) hA hE hAn).comp
      (f := fun w : ℝ × ℝ => (w.2, w.1)) hG hD : ContDiffOn ℝ ∞ du (univ ×ˢ S)), ((repairE_joint_contDiffOn (P := ℝ) lam a b (S := S) (A := A) (d := debt) hA hE hAn).comp
      (f := fun w : ℝ × ℝ => (w.2, w.1)) hG hD : ContDiffOn ℝ ∞ de (univ ×ˢ S)), ?_, ?_, ?_⟩
  · intro eta
    exact repairU_tsupport lam (A eta) a b (debt eta) hab
  · intro eta
    exact repairE_tsupport lam (A eta) a b (debt eta) hab
  · intro eta hC
    simpa [du, de, zero_sub] using (fun (lam A a b : ℝ) target {n : ℕ} (hn : 0 < n)
      (u e : History) omega (hlam : 0 < lam) (hA : A ≠ 0)
      (ha : 0 < a) (hab : a < b)
      (hu : ∀ R ∈ Ioo a b, u 0 R = 0)
      (he : ∀ R ∈ Ioo a b, e 0 R = FiveRowRank.background lam A R)
      (hH : ∀ i, IntegrableOn (rowDensity n u e omega · i) (Ioi 0)) ↦ show moments n (increment u n (repairU lam A a b (target - moments n u e omega)))
        (increment e n (repairE lam A a b (target - moments n u e omega))) omega = target by
        rw [moments_repair lam A a b _ hn u e omega hlam hA ha hab hu he hH]
        abel) lam (A eta) a b 0 hn
      (slice u eta) (slice e eta) (fun R => omega (R, eta)) hlam (hAn eta hC) ha hab
      (hU₀ eta hC) (hE₀ eta hC) ((fun {S : Set ℝ} {n : ℕ}
          {u e : JointHistory} {omega : JointProfile}
          (hd : ∀ i, ContinuousOn (jointRowDensity n u e omega · i) (univ ×ˢ S))
          {B : ℝ} (hs : ∀ eta ∈ S, ∀ R, B ≤ R → jointRowDensity n u e omega (R, eta) = 0)
          {eta : ℝ} (hC : eta ∈ S) i ↦ show IntegrableOn (fun R => rowDensity n (slice u eta) (slice e eta)
            (fun r => omega (r, eta)) R i) (Ioi 0) by
            have positive_integrableOn_of_compact {f : Profile} {B : ℝ}
                (hf : ContinuousOn f (Icc 0 B)) (hs : ∀ R, B ≤ R → f R = 0) :
                IntegrableOn f (Ioi 0) := by
              apply (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
              apply Filter.Eventually.of_forall
              intro R hR
              exact hs R (show B < R by
                  by_contra h
                  exact hR.2 ⟨hR.1, le_of_not_gt h⟩).le
            apply positive_integrableOn_of_compact (B := B)
            · exact (hd i).comp (continuous_id.prodMk continuous_const).continuousOn
                (fun R hR => ⟨mem_univ _, hC⟩)
            · intro R hR
              exact congrFun (hs eta hC R hR) i) (S := S) (n := n) (u := u) (e := e)
          (omega := omega) (B := B) (fun i => (hd i).continuousOn) hs hC)

end PhysicalHistories

end NavierStokes.PositiveOrderMoments
