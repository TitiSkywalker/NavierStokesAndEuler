module

public import NavierStokes.UniformCone
public import NavierStokes.LoopVariance
public import NavierStokes.ParametricRephase
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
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
public import Init.SizeOf
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Algebra.Field.Periodic
open Real

@[expose] public section

/-!
# Construction of the true-cone loop

This file assembles the actual exponential moment inverse, a smooth speed
correction, compact uniform cone margins, and the smooth phase change.
-/

namespace NavierStokes.TrueConeLoop

noncomputable section

open Set Filter MeasureTheory
open SmoothLoop LoopMoments LoopVariance ConeAlgebra
open scoped ContDiff Topology Interval

def lowSpeed (δ : ℝ) : ℝ := 2 + δ / 8
def highSpeed (δ : ℝ) : ℝ := 2 + δ / 4
def targetSpeed (δ : ℝ) : ℝ := 2 + δ / 2

def speedCutoff (δ v : ℝ) : ℝ :=
  1 - smoothTransition ((v - lowSpeed δ) / (δ / 8))

theorem speedCutoff_mem_Icc δ v : speedCutoff δ v ∈ Icc (0 : ℝ) 1 := by
  have hlo := smoothTransition.nonneg ((v - lowSpeed δ) / (δ / 8))
  have hhi := smoothTransition.le_one ((v - lowSpeed δ) / (δ / 8))
  unfold speedCutoff
  constructor <;> linarith

theorem speedCutoff_zero δ v (hδ : 0 < δ) (hv : highSpeed δ ≤ v) : speedCutoff δ v = 0 := by
  simp [speedCutoff, smoothTransition.one_of_one_le (show 1 ≤ (v - lowSpeed δ) / (δ / 8) by
      apply (le_div_iff₀ (by positivity : 0 < δ / 8)).2
      dsimp [lowSpeed, highSpeed] at *
      linarith), sub_self]

def correctionRoot (δ v : ℝ) : ℝ := speedCutoff δ v * sqrt (targetSpeed δ - v)
def correction (δ v : ℝ) : ℝ := correctionRoot δ v ^ 2
def correctedSpeed (δ v : ℝ) : ℝ := v + correction δ v

theorem correctionRoot_zero δ v (hδ : 0 < δ) (hv : highSpeed δ ≤ v) :
    correctionRoot δ v = 0 := by
  simp [correctionRoot, speedCutoff_zero δ v hδ hv, zero_mul]

theorem correctionRoot_contDiff δ (hδ : 0 < δ) : ContDiff ℝ ∞ (correctionRoot δ) := by
  apply contDiff_iff_contDiffAt.2
  intro v
  by_cases hv : v < targetSpeed δ
  · exact ((fun δ ↦ show ContDiff ℝ ∞ (speedCutoff δ) by
      exact contDiff_const.sub (smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const (δ / 8)))) δ).contDiffAt.mul
      ((contDiffAt_const.sub contDiffAt_id).sqrt (ne_of_gt (sub_pos.2 hv)))
  · have hA : highSpeed δ < v := by
      dsimp [highSpeed, targetSpeed] at *
      linarith
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : ℝ)) v).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hA] with w hw
    exact correctionRoot_zero δ w hδ hw.le

theorem correctionRoot_nonneg δ v : 0 ≤ correctionRoot δ v :=
  mul_nonneg (speedCutoff_mem_Icc δ v).1 (sqrt_nonneg _)

theorem correction_nonneg δ v : 0 ≤ correction δ v := sq_nonneg _

theorem correction_formula δ v (hδ : 0 < δ) :
    correction δ v = speedCutoff δ v ^ 2 * (targetSpeed δ - v) := by
  by_cases hv : highSpeed δ ≤ v
  · simp [correction, correctionRoot_zero δ v hδ hv, speedCutoff_zero δ v hδ hv,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  · have hA : 0 ≤ targetSpeed δ - v := by
      dsimp [targetSpeed, highSpeed] at *
      linarith
    simp [correction, correctionRoot, mul_pow, sq_sqrt hA]

theorem correction_le_gap δ v (hδ : 0 < δ) (hv : v ≤ highSpeed δ) :
    correction δ v ≤ targetSpeed δ - v := by
  have hz := speedCutoff_mem_Icc δ v
  rw [correction_formula δ v hδ]
  simpa [one_mul] using mul_le_mul_of_nonneg_right (show speedCutoff δ v ^ 2 ≤ 1 by nlinarith [hz.1, hz.2]) (show 0 ≤ targetSpeed δ - v by
      dsimp [highSpeed, targetSpeed] at *
      linarith)

theorem correctedSpeed_gt_two δ v (hδ : 0 < δ) : 2 < correctedSpeed δ v := by
  by_cases hv : v ≤ lowSpeed δ
  · rw [correctedSpeed, correction_formula δ v hδ, (fun (δ v : ℝ) (hδ : 0 < δ) (hv : v ≤ lowSpeed δ) ↦ show speedCutoff δ v = 1 by
      simp [speedCutoff, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hv) (by positivity) : (v - lowSpeed δ) / (δ / 8) ≤ 0), sub_zero]) δ v hδ hv]
    dsimp [targetSpeed]
    linarith
  · grind [correctedSpeed, lowSpeed, correction_nonneg]

def varianceRoot (a δ v : ℝ) : ℝ := correctionRoot δ v / sqrt a

theorem varianceRoot_nonneg a δ v : 0 ≤ varianceRoot a δ v :=
  div_nonneg (correctionRoot_nonneg δ v) (sqrt_nonneg a)

theorem varianceRoot_sq a δ v (ha : 0 < a) :
    varianceRoot a δ v ^ 2 = correction δ v / a := by
  simp [varianceRoot, div_pow, sq_sqrt ha.le, correction]

theorem solvedTilt_fixed_joint_contDiff d (hd : d ≠ 0) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => solvedTilt z.1.1 d z.1.2 z.2.1 z.2.2) := solvedTilt_smooth_family _ _ _ _ _ contDiff_fst.fst contDiff_const
    contDiff_fst.snd contDiff_snd.fst contDiff_snd.snd (fun _ => hd)

theorem solvedTilt_continuous_family {X} [TopologicalSpace X]
    (m p r θ : X → ℝ) d (hd : d ≠ 0)
    (hm : Continuous m) (hp : Continuous p) (hr : Continuous r) (hθ : Continuous θ) :
    Continuous (fun x => solvedTilt (m x) d (p x) (r x) (θ x)) :=
  (solvedTilt_fixed_joint_contDiff d hd).continuous.comp ((hm.prodMk hp).prodMk (hr.prodMk hθ))

def nominalSpeed (a m : ℝ) : ℝ := a * (1 + m ^ 2)
def seedRho (a m δ : ℝ) : ℝ := correction δ (nominalSpeed a m)
def seedSpeed (a m δ : ℝ) : ℝ := correctedSpeed δ (nominalSpeed a m)
def seedTilt (a m d p δ θ : ℝ) : ℝ :=
  solvedTilt m d p (varianceRoot a δ (nominalSpeed a m)) θ

theorem seedSpeed_gt_two a m δ (hδ : 0 < δ) : 2 < seedSpeed a m δ :=
  correctedSpeed_gt_two δ (nominalSpeed a m) hδ

theorem seedTilt_contDiff a m d p δ : ContDiff ℝ ∞ (seedTilt a m d p δ) :=
  solvedTilt_contDiff _ _ _ _

theorem seedTilt_periodic a m d p δ : Function.Periodic (seedTilt a m d p δ) (2 * Real.pi) :=
  solvedTilt_periodic _ _ _ _

theorem seedTilt_mean a m d p δ : angularMean (seedTilt a m d p δ) = m :=
  solvedTilt_mean _ _ _ _

theorem seedTilt_variance a m d p δ (ha : 0 < a) (hd : d ≠ 0) :
    angularMean (fun θ => (seedTilt a m d p δ θ - m) ^ 2) = seedRho a m δ / a := by
  unfold seedTilt
  rw [solvedTilt_variance _ _ _ _ hd, varianceRoot_sq a δ _ ha]
  rfl

theorem seedTilt_nominal_of_inactive a m d p δ
    (hzero : speedCutoff δ (nominalSpeed a m) = 0) : seedTilt a m d p δ = (fun _ => m) := by
  funext θ
  unfold seedTilt varianceRoot correctionRoot
  rw [hzero, zero_mul, zero_div]
  exact solvedTilt_zero_target m d p θ

theorem seedSpeed_nominal_of_inactive a m δ
    (hzero : speedCutoff δ (nominalSpeed a m) = 0) : seedSpeed a m δ = nominalSpeed a m := by grind [seedSpeed, correctedSpeed, correction, correctionRoot, zero_mul, add_zero, zero_pow]

def seedDensity (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) : CircleDensity :=
  densityOfTilt (seedTilt a m d p δ) a m (seedRho a m δ) (seedSpeed a m δ) ha
    (lt_trans (by norm_num) (seedSpeed_gt_two a m δ hδ))
    (seedTilt_contDiff a m d p δ) (seedTilt_periodic a m d p δ)
    (seedTilt_mean a m d p δ) (seedTilt_variance a m d p δ ha hd) rfl

def constructedA (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) : ℝ → ℝ :=
  rephase (seedDensity a m d p δ ha hd hδ) (fun θ => loopA (seedSpeed a m δ) (seedTilt a m d p δ θ))

def constructedC (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) : ℝ → ℝ :=
  rephase (seedDensity a m d p δ ha hd hδ) (fun θ => loopC (seedSpeed a m δ) (seedTilt a m d p δ θ))

def InTrueCone (p₁ p₂ A C : ℝ) : Prop :=
  0 < A ∧ 2 < A * (1 + (C / A) ^ 2) ∧ 2 < p₁ + p₂ * (C / A) ∧
    A * (1 + (C / A) ^ 2) < coneBound (p₁ + p₂ * (C / A)) (p₂ - p₁ * (C / A))

theorem constructed_periodic a m d p δ ha hd hδ :
    Function.Periodic (constructedA a m d p δ ha hd hδ) 1 ∧
      Function.Periodic (constructedC a m d p δ ha hd hδ) 1 := by
  have h := periodic_loop_shears (seedTilt a m d p δ) (seedSpeed a m δ) (seedTilt_periodic a m d p δ)
  exact ⟨rephase_periodic _ _ h.1, rephase_periodic _ _ h.2⟩

theorem constructed_means a m d p δ ha hd hδ :
    (∫ φ in (0 : ℝ)..1, constructedA a m d p δ ha hd hδ φ) = a ∧
      (∫ φ in (0 : ℝ)..1, constructedC a m d p δ ha hd hδ φ) = a * m := by
  have hs := smooth_loop_shears (seedTilt a m d p δ) (seedSpeed a m δ) (seedTilt_contDiff a m d p δ)
  have hA := angular_rephasing_moments (seedTilt a m d p δ) a m (seedRho a m δ)
    (seedSpeed a m δ) (ne_of_gt ha) (ne_of_gt (lt_trans (by norm_num) (seedSpeed_gt_two a m δ hδ)) : seedSpeed a m δ ≠ 0) (seedTilt_contDiff a m d p δ).continuous
    (seedTilt_mean a m d p δ) (seedTilt_variance a m d p δ ha hd) rfl
  constructor
  · unfold constructedA
    rw [integral_rephase _ _ hs.1.continuous]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      loopA (seedSpeed a m δ) (seedTilt a m d p δ θ) *
      (phaseDensity a (seedSpeed a m δ) (seedTilt a m d p δ θ) / (2 * Real.pi))) = a
    simp_rw [← mul_div_assoc, mul_comm (loopA _ _) (phaseDensity _ _ _)]
    rw [intervalIntegral.integral_div]
    exact hA.2.1
  · unfold constructedC
    rw [integral_rephase _ _ hs.2.continuous]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      loopC (seedSpeed a m δ) (seedTilt a m d p δ θ) *
      (phaseDensity a (seedSpeed a m δ) (seedTilt a m d p δ θ) / (2 * Real.pi))) = a * m
    simp_rw [← mul_div_assoc, mul_comm (loopC _ _) (phaseDensity _ _ _)]
    rw [intervalIntegral.integral_div]
    exact hA.2.2

theorem constructed_trueCone (a m p₁ p₂ d δ R : ℝ) ha (hd : 0 < d)
    hδ (hδ₁ : δ ≤ 1) (hR : sqrt (3 / a) ≤ R)
    (hmargin : 2 ≤ p₁ + p₂ * m - d)
    (hrelaxed : nominalSpeed a m < coneBound (p₁ + p₂ * m) (p₂ - p₁ * m))
    (hU : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ,
      2 + δ ≤ coneBound (p₁ + p₂ * solvedTilt m d p₂ r θ)
        (p₂ - p₁ * solvedTilt m d p₂ r θ)) :
    ∀ φ, InTrueCone p₁ p₂ (constructedA a m d p₂ δ ha (ne_of_gt hd) hδ φ)
      (constructedC a m d p₂ δ ha (ne_of_gt hd) hδ φ) := by
  intro φ
  have hv := seedSpeed_gt_two a m δ hδ
  have hB : 0 < seedSpeed a m δ := lt_trans (by norm_num) hv
  let θ := (phaseHomeomorph (seedDensity a m d p₂ δ ha (ne_of_gt hd) hδ)).symm φ
  change InTrueCone p₁ p₂ (loopA (seedSpeed a m δ) (seedTilt a m d p₂ δ θ))
    (loopC (seedSpeed a m δ) (seedTilt a m d p₂ δ θ))
  unfold InTrueCone
  rw [loop_slope _ _ (ne_of_gt hB), loop_speed]
  exact ⟨loopA_pos _ _ hB, hv, ((fun (a m p₁ p₂ d δ R : ℝ) (ha : 0 < a) (hd : 0 < d)
      (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hR : sqrt (3 / a) ≤ R)
      (hmargin : 2 ≤ p₁ + p₂ * m - d)
      (hrelaxed : nominalSpeed a m < coneBound (p₁ + p₂ * m) (p₂ - p₁ * m))
      (hU : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ,
        2 + δ ≤ coneBound (p₁ + p₂ * solvedTilt m d p₂ r θ)
          (p₂ - p₁ * solvedTilt m d p₂ r θ)) ↦ show ∀ θ, 2 < p₁ + p₂ * seedTilt a m d p₂ δ θ ∧
        seedSpeed a m δ < coneBound (p₁ + p₂ * seedTilt a m d p₂ δ θ)
          (p₂ - p₁ * seedTilt a m d p₂ δ θ) by
      intro θ
      constructor
      · exact solvedTilt_projection p₁ m d p₂ _ hd hmargin θ
      · by_cases hA : speedCutoff δ (nominalSpeed a m) = 0
        · rw [seedTilt_nominal_of_inactive a m d p₂ δ hA,
                seedSpeed_nominal_of_inactive a m δ hA]
          exact hrelaxed
        · have hv0 : 0 < nominalSpeed a m := mul_pos ha (one_add_sq_pos m)
          have hr : varianceRoot a δ (nominalSpeed a m) ∈ Icc (0 : ℝ) R :=
            ⟨varianceRoot_nonneg _ _ _,
              ((fun (amin a δ v : ℝ) (hD : 0 < amin) (ha : amin ≤ a)
          (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hv : 0 < v) ↦ show varianceRoot a δ v ≤ sqrt (3 / amin) by
                  have hap : 0 < a := lt_of_lt_of_le hD ha
                  have hsq : varianceRoot a δ v ^ 2 ≤ 3 / amin := by
                    rw [varianceRoot_sq a δ v hap]
                    exact (div_le_div_of_nonneg_right (((fun (δ v : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hv : 0 < v) ↦ show correction δ v < 3 by
                        by_cases hh : highSpeed δ ≤ v
                        · rw [(fun (δ v : ℝ) (hδ : 0 < δ) (hv : highSpeed δ ≤ v) ↦ show correction δ v = 0 by simp [correction, correctionRoot_zero δ v hδ hv, zero_pow (by decide : (2 : ℕ) ≠ 0)]) δ v hδ hh]
                          norm_num
                        · have h := correction_le_gap δ v hδ (le_of_not_ge hh)
                          dsimp [targetSpeed] at h
                          linarith) δ v hδ hδ₁ hv).le) hap.le).trans
                      (div_le_div_of_nonneg_left (by norm_num) hD ha)
                  have hR := sq_sqrt (show 0 ≤ 3 / amin by positivity)
                  have hp := sqrt_nonneg (3 / amin)
                  nlinarith only [varianceRoot_nonneg a δ v, hB, hrelaxed, hU, hA, hv0, hD, ha, hδ, hδ₁, hv, hap, hsq, hR, hp]) a a δ _ ha le_rfl hδ hδ₁ hv0).trans hR⟩
          have hu := hU _ hr θ
          have hv := (fun (δ v : ℝ) (hδ : 0 < δ)
          (hC : speedCutoff δ v ≠ 0) ↦ show correctedSpeed δ v ≤ targetSpeed δ by
              have h := correction_le_gap δ v hδ (show v ≤ highSpeed δ by
                  by_contra h
                  exact hC (speedCutoff_zero δ v hδ (le_of_lt (lt_of_not_ge h))))
              dsimp [correctedSpeed]
              linarith) δ (nominalSpeed a m) hδ hA
          dsimp [targetSpeed] at hv
          change seedSpeed a m δ ≤ 2 + δ / 2 at hv
          change 2 + δ ≤ coneBound (p₁ + p₂ * seedTilt a m d p₂ δ θ)
            (p₂ - p₁ * seedTilt a m d p₂ δ θ) at hu
          linarith) a m p₁ p₂ d δ R ha hd hδ hδ₁ hR hmargin hrelaxed hU θ)⟩

structure FamilyChoices {X : Type*} (a m p₁ p₂ : X → ℝ) (K B : Set X) where
  aMin : ℝ
  d : ℝ
  radius : ℝ
  maxAmplitude : ℝ
  delta : ℝ
  aMin_pos : 0 < aMin
  d_pos : 0 < d
  radius_eq : radius = sqrt (3 / aMin)
  maxAmplitude_pos : 0 < maxAmplitude
  delta_pos : 0 < delta
  delta_le_one : delta ≤ 1
  aMin_le : ∀ x ∈ K, aMin ≤ a x
  projection_margin : ∀ x ∈ K, 2 ≤ p₁ x + p₂ x * m x - d
  amplitude_large : ∀ x ∈ K, 3 / aMin < tiltVariance d (p₂ x) maxAmplitude
  cone_margin : ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) radius, ∀ θ,
    2 + delta ≤ coneBound (p₁ x + p₂ x * solvedTilt (m x) d (p₂ x) r θ)
      (p₂ x - p₁ x * solvedTilt (m x) d (p₂ x) r θ)
  boundary_inactive : ∀ x ∈ B, highSpeed delta < nominalSpeed (a x) (m x)

theorem exists_family_choices {X} [TopologicalSpace X]
    a m p₁ p₂ {K B : Set X} (hK : IsCompact K) (hB : IsCompact B)
    (ha : Continuous a) (hm : Continuous m) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (haK : ∀ x ∈ K, 0 < a x) (hPK : ∀ x ∈ K, 2 < p₁ x + p₂ x * m x)
    (htrueB : ∀ x ∈ B, 2 < nominalSpeed (a x) (m x)) :
    Nonempty (FamilyChoices a m p₁ p₂ K B) := by
  obtain ⟨amin, hE, hC⟩ := IsCompact.exists_forall_le' hK ha.continuousOn haK
  obtain ⟨ep, hep, hI⟩ := IsCompact.exists_forall_le' hK
    ((hp₁.fun_add (hp₂.fun_mul hm)).fun_sub continuous_const).continuousOn
    (fun x hx => sub_pos.2 (hPK x hx))
  let d := ep / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hA : ∀ x ∈ K, 2 ≤ p₁ x + p₂ x * m x - d := by grind
  let R := sqrt (3 / amin)
  obtain ⟨M, hM, hML⟩ := uniform_variance_amplitude (hK.image hp₂) d (3 / amin) hd (by positivity)
  obtain ⟨eu, heu, hG⟩ : ∃ ε, 0 < ε ∧ ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) R, ∀ θ,
      2 + ε ≤ coneBound (p₁ x + p₂ x * solvedTilt (m x) d (p₂ x) r θ)
        (p₂ x - p₁ x * solvedTilt (m x) d (p₂ x) r θ) := by
    let Q : Set (X × (ℝ × ℝ)) := K ×ˢ (Icc 0 R ×ˢ Icc 0 (2 * Real.pi))
    let t : X × (ℝ × ℝ) → ℝ := fun z => solvedTilt (m z.1) d (p₂ z.1) z.2.1 z.2.2
    have ht : Continuous t := solvedTilt_continuous_family _ _ _ _ d (ne_of_gt hd)
      (hm.comp continuous_fst) (hp₂.comp continuous_fst) continuous_snd.fst continuous_snd.snd
    let P : X × (ℝ × ℝ) → ℝ := fun z => p₁ z.1 + p₂ z.1 * t z
    let J : X × (ℝ × ℝ) → ℝ := fun z => p₂ z.1 - p₁ z.1 * t z
    obtain ⟨ε, hε, hb⟩ := IsCompact.exists_forall_le' (hK.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact Q)
      ((UniformCone.continuous_coneBound.comp (((hp₁.comp continuous_fst).add ((hp₂.comp continuous_fst).mul ht) : Continuous P).prodMk
          (((hp₂.comp continuous_fst).sub ((hp₁.comp continuous_fst).mul ht) : Continuous J).prodMk (continuous_const : Continuous (fun _ => (0 : ℝ))))) : Continuous (fun z => coneBound (P z) (J z))).sub continuous_const).continuousOn (fun z hz => by
        apply sub_pos.2
        apply coneBound_gt_two
        exact solvedTilt_projection (p₁ z.1) (m z.1) d (p₂ z.1) z.2.1 hd (hA z.1 hz.1) z.2.2)
    refine ⟨ε, hε, fun x hx r hr θ => ?_⟩
    obtain ⟨θ₀, hθ₀, heq⟩ := (solvedTilt_periodic (m x) d (p₂ x) r).exists_mem_Ico₀ two_pi_pos θ
    have hD := hb (x, r, θ₀) ⟨hx, hr, ⟨hθ₀.1, hθ₀.2.le⟩⟩
    dsimp [P, J] at hD
    rw [heq]
    linarith
  have hF : Continuous (fun x => nominalSpeed (a x) (m x)) :=
    ha.mul (continuous_const.add (hm.pow 2))
  obtain ⟨eb, heb, hH⟩ := IsCompact.exists_forall_le' hB
    (hF.fun_sub continuous_const).continuousOn (fun x hx => sub_pos.2 (htrueB x hx))
  let δ := min 1 (min eu eb)
  have hδb : δ ≤ eb := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨amin, d, R, M, δ, hE, hd, rfl, hM, (lt_min (by norm_num) (lt_min heu heb) : 0 < δ), min_le_left _ _, hC,
    hA, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact hML (p₂ x) (mem_image_of_mem p₂ hx)
  · grind [min_le_left]
  · simp [highSpeed]
    grind

section SmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem seedSpeed_family_contDiff (a m : E → ℝ) δ
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun x => seedSpeed (a x) (m x) δ) := by
  have hn := (ha.mul (contDiff_const.add (hm.pow 2)) : ContDiff ℝ ∞ (fun x => nominalSpeed (a x) (m x)))
  exact hn.add (((correctionRoot_contDiff δ hδ).comp hn).pow 2)

theorem seedTilt_family_contDiffOn (a m p : E → ℝ) d δ
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
    (hd : d ≠ 0) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (fun z => seedTilt (a z.1) (m z.1) d (p z.1) δ z.2)
      ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := by
  let S : Set (E × ℝ) := {x | 0 < a x} ×ˢ (univ : Set ℝ)
  have haf : ContDiffOn ℝ ∞ (fun z => a z.1) S := (ha.comp contDiff_fst).contDiffOn
  have hmf : ContDiffOn ℝ ∞ (fun z => m z.1) S := (hm.comp contDiff_fst).contDiffOn
  exact (solvedTilt_fixed_joint_contDiff d hd).comp_contDiffOn
    ((hmf.prodMk ((hp.comp contDiff_fst).contDiffOn : ContDiffOn ℝ ∞ (fun z => p z.1) S)).prodMk ((((correctionRoot_contDiff δ hδ).comp_contDiffOn (haf.mul (contDiffOn_const.add (hmf.pow 2)) : ContDiffOn ℝ ∞ (fun z => nominalSpeed (a z.1) (m z.1)) S)).div (haf.sqrt (fun z hz => ne_of_gt hz.1) : ContDiffOn ℝ ∞ (fun z => sqrt (a z.1)) S)
        (fun z hz => ne_of_gt (sqrt_pos.2 hz.1)) : ContDiffOn ℝ ∞
      (fun z => varianceRoot (a z.1) δ (nominalSpeed (a z.1) (m z.1))) S).prodMk contDiff_snd.contDiffOn))

def constantDensity : CircleDensity where
  rate _ := 1 / (2 * Real.pi)
  smooth := contDiff_const
  positive _ := one_div_pos.2 two_pi_pos
  periodic := fun _ => rfl
  integral_one := by
    rw [intervalIntegral.integral_const]
    simp [sub_zero, smul_eq_mul]
    field_simp [pi_ne_zero]

def familyDensity (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ) : E → CircleDensity :=
  fun x => if hx : 0 < a x then seedDensity (a x) (m x) d (p x) δ hx hd hδ else constantDensity

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem familyDensity_eq a m p d δ hd hδ
    (x : E) hx :
    familyDensity a m p d δ hd hδ x = seedDensity (a x) (m x) d (p x) δ hx hd hδ := by
  simp [familyDensity, dite_eq_left hx]

def unphasedA (a m p : E → ℝ) (d δ : ℝ) (z : E × ℝ) : ℝ :=
  loopA (seedSpeed (a z.1) (m z.1) δ) (seedTilt (a z.1) (m z.1) d (p z.1) δ z.2)

def unphasedC (a m p : E → ℝ) (d δ : ℝ) (z : E × ℝ) : ℝ :=
  loopC (seedSpeed (a z.1) (m z.1) δ) (seedTilt (a z.1) (m z.1) d (p z.1) δ z.2)

def familyA (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ) (z : E × ℝ) : ℝ :=
  rephase (familyDensity a m p d δ hd hδ z.1)
    (fun θ => unphasedA a m p d δ (z.1, θ)) z.2

def familyC (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ) (z : E × ℝ) : ℝ :=
  rephase (familyDensity a m p d δ hd hδ z.1)
    (fun θ => unphasedC a m p d δ (z.1, θ)) z.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem familyA_eq_constructed a m p d δ hd hδ
    (x : E) hx :
    (fun φ => familyA a m p d δ hd hδ (x, φ)) = constructedA (a x) (m x) d (p x) δ hx hd hδ := by
  funext φ
  unfold familyA
  rw [familyDensity_eq a m p d δ hd hδ x hx]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem familyC_eq_constructed a m p d δ hd hδ
    (x : E) hx :
    (fun φ => familyC a m p d δ hd hδ (x, φ)) = constructedC (a x) (m x) d (p x) δ hx hd hδ := by
  funext φ
  unfold familyC
  rw [familyDensity_eq a m p d δ hd hδ x hx]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem family_pointwise_properties a m p₁ p₂ {K B : Set E}
    (c : FamilyChoices a m p₁ p₂ K B)
    (hrelaxed : ∀ x ∈ K, nominalSpeed (a x) (m x) <
      coneBound (p₁ x + p₂ x * m x) (p₂ x - p₁ x * m x)) :
    ∀ x ∈ K,
      Function.Periodic (fun φ => familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) 1 ∧
      Function.Periodic (fun φ => familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) 1 ∧
      (∫ φ in (0 : ℝ)..1, familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) = a x ∧
      (∫ φ in (0 : ℝ)..1, familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) = a x * m x ∧
      ∀ φ, InTrueCone (p₁ x) (p₂ x)
        (familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ))
        (familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) := by
  intro x hx
  have hax : 0 < a x := lt_of_lt_of_le c.aMin_pos (c.aMin_le x hx)
  have hAe := familyA_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hax
  have hCe := familyC_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hax
  have hp := constructed_periodic (a x) (m x) c.d (p₂ x) c.delta hax (ne_of_gt c.d_pos) c.delta_pos
  have hm := constructed_means (a x) (m x) c.d (p₂ x) c.delta hax (ne_of_gt c.d_pos) c.delta_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hAe]
    exact hp.1
  · rw [hCe]
    exact hp.2
  · simpa [hAe] using hm.1
  · simpa [hCe] using hm.2
  · intro φ
    rw [congrFun hAe φ, congrFun hCe φ]
    exact (constructed_trueCone (a x) (m x) (p₁ x) (p₂ x) c.d c.delta c.radius hax c.d_pos
        c.delta_pos c.delta_le_one (show sqrt (3 / a x) ≤ c.radius by
            rw [c.radius_eq]
            exact sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) c.aMin_pos (c.aMin_le x hx))) (c.projection_margin x hx) (hrelaxed x hx) (c.cone_margin x hx)) φ

omit [NormedSpace ℝ E] in
theorem family_nominal_neighborhood a m p₁ p₂ {K B : Set E}
    (c : FamilyChoices a m p₁ p₂ K B) (ha : Continuous a) (hm : Continuous m) (hBK : B ⊆ K) :
    ∃ N, IsOpen N ∧ B ⊆ N ∧ N ⊆ {x | 0 < a x} ∧
      ∀ x ∈ N, ∀ φ,
        familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ) = a x ∧
        familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ) = a x * m x := by
  let N : Set E := {x | 0 < a x} ∩ {x | highSpeed c.delta < nominalSpeed (a x) (m x)}
  refine ⟨N, ((isOpen_lt continuous_const ha).inter (isOpen_lt continuous_const (ha.mul (continuous_const.add (hm.pow 2)) : Continuous (fun x => nominalSpeed (a x) (m x)))) : IsOpen N), (show B ⊆ N by
      intro x hx
      exact ⟨lt_of_lt_of_le c.aMin_pos (c.aMin_le x (hBK hx)), c.boundary_inactive x hx⟩), inter_subset_left, ?_⟩
  intro x hx φ
  have hn := (fun (a m d p δ : ℝ) ha hd hδ
      (hh : highSpeed δ ≤ nominalSpeed a m) ↦ show constructedA a m d p δ ha hd hδ = (fun _ => a) ∧
        constructedC a m d p δ ha hd hδ = (fun _ => a * m) by
      have hz := speedCutoff_zero δ (nominalSpeed a m) hδ hh
      have ht := seedTilt_nominal_of_inactive a m d p δ hz
      have hv := seedSpeed_nominal_of_inactive a m δ hz
      constructor <;> funext φ <;> dsimp [constructedA, constructedC, rephase] <;> rw [ht, hv]
      · unfold loopA nominalSpeed
        exact mul_div_cancel_right₀ a (ne_of_gt (one_add_sq_pos m))
      · unfold loopC nominalSpeed
        have hnz := ne_of_gt (one_add_sq_pos m)
        field_simp) (a x) (m x) c.d (p₂ x) c.delta hx.1
    (ne_of_gt c.d_pos) c.delta_pos hx.2.le
  rw [congrFun (familyA_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hx.1) φ, congrFun (familyC_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hx.1) φ, hn.1, hn.2]
  exact ⟨rfl, rfl⟩

theorem family_joint_contDiffOn [FiniteDimensional ℝ E]
    (a m p : E → ℝ) d δ
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
    hd hδ :
    ContDiffOn ℝ ∞ (familyA a m p d δ hd hδ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) ∧
      ContDiffOn ℝ ∞ (familyC a m p d δ hd hδ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := by
  have hU : IsOpen {x | 0 < a x} := isOpen_lt continuous_const ha.continuous
  have hA := (fun (a m p : E → ℝ) (d δ : ℝ)
      (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
      hd hδ ↦ show ContDiffOn ℝ ∞ (fun z => (familyDensity a m p d δ hd hδ z.1).rate z.2)
        ({x | 0 < a x} ×ˢ (univ : Set ℝ)) by
      apply (show ContDiffOn ℝ ∞ (fun z =>
          phaseDensity (a z.1) (seedSpeed (a z.1) (m z.1) δ) (seedTilt (a z.1) (m z.1) d (p z.1) δ z.2) /
            (2 * Real.pi)) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) by
          exact (((ha.comp contDiff_fst).contDiffOn.mul (contDiffOn_const.add ((seedTilt_family_contDiffOn a m p d δ ha hm hp hd hδ).pow 2))).div
            ((seedSpeed_family_contDiff a m δ ha hm hδ).comp contDiff_fst : ContDiff ℝ ∞ (fun z => seedSpeed (a z.1) (m z.1) δ)).contDiffOn (fun z _ => ne_of_gt (lt_trans (by norm_num)
              (seedSpeed_gt_two (a z.1) (m z.1) δ hδ)))).div_const _).congr
      intro z hz
      exact (fun (a m p : E → ℝ) (d δ : ℝ) hd hδ
          x (hx : 0 < a x) θ ↦ show (familyDensity a m p d δ hd hδ x).rate θ =
            phaseDensity (a x) (seedSpeed (a x) (m x) δ) (seedTilt (a x) (m x) d (p x) δ θ) /
              (2 * Real.pi) by
          rw [familyDensity_eq a m p d δ hd hδ x hx]
          rfl) a m p d δ hd hδ z.1 hz.1 z.2) a m p d δ ha hm hp hd hδ
  have hf := (fun (a m p : E → ℝ) (d δ : ℝ)
      (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
      (hd : d ≠ 0) (hδ : 0 < δ) ↦ show ContDiffOn ℝ ∞ (unphasedA a m p d δ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) ∧
        ContDiffOn ℝ ∞ (unphasedC a m p d δ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) by
      have ht := seedTilt_family_contDiffOn a m p d δ ha hm hp hd hδ
      have hv : ContDiffOn ℝ ∞ (fun z => seedSpeed (a z.1) (m z.1) δ)
          ({x | 0 < a x} ×ˢ (univ : Set ℝ)) :=
        ((seedSpeed_family_contDiff a m δ ha hm hδ).comp contDiff_fst).contDiffOn
      have hB : ContDiffOn ℝ ∞
          (fun z => 1 + seedTilt (a z.1) (m z.1) d (p z.1) δ z.2 ^ 2)
          ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := contDiffOn_const.add (ht.pow 2)
      have hnz : ∀ z ∈ ({x | 0 < a x} ×ˢ (univ : Set ℝ)),
          1 + seedTilt (a z.1) (m z.1) d (p z.1) δ z.2 ^ 2 ≠ 0 :=
        fun z _ => ne_of_gt (one_add_sq_pos _)
      exact ⟨hv.div hB hnz, (hv.mul ht).div hB hnz⟩) a m p d δ ha hm hp hd hδ
  exact ⟨ParametricRephase.rephaseFamily_contDiffOn (familyDensity a m p d δ hd hδ)
      (unphasedA a m p d δ) _ hU hA hf.1,
    ParametricRephase.rephaseFamily_contDiffOn (familyDensity a m p d δ hd hδ)
      (unphasedC a m p d δ) _ hU hA hf.2⟩

end SmoothFamily

end

end NavierStokes.TrueConeLoop
