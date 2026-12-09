module

public import NavierStokes.ModulatedHistories
public import NavierStokes.ModulatedStockBounds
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
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Std.Data.DTreeMap.Internal.Balancing
public import NavierStokes.ParametricModulation
public import NavierStokes.StressActivation
public import NavierStokes.UniformCone
open Real

@[expose] public section

/-!
# The true cone after radial modulation

The error estimates below concern the genuine derivatives of the realized
profiles. Their constants are obtained from the constructed periodic
primitives on compact sets, independently of the modulation frequency.
-/

noncomputable section

namespace NavierStokes.ModulatedCone

open Set
open scoped Topology ContDiff
open ParametricModulation

/-- The actual angular shear of an angular profile `E`. -/
noncomputable def angularShear (E : RadialParameter → ℝ) (p : RadialParameter) : ℝ :=
  1 - 2 * p.1 * deriv (fun X => E (X, p.2)) p.1 / E p

/-- The signed axial shear, in the `C = -b` convention of `TrueConeLoop`. -/
noncomputable def signedAxialShear (E U : RadialParameter → ℝ) (p : RadialParameter) : ℝ :=
  -(2 * p.1 * deriv (fun X => U (X, p.2)) p.1 / E p)

/-- Compactness bounds a continuous periodic family at all real phases. -/
theorem compact_periodic_bound {X} [TopologicalSpace X]
    {K} (hK : IsCompact K) (F : X × ℝ → ℝ)
    (hF : ContinuousOn F (K ×ˢ (univ : Set ℝ)))
    (hperiod : ∀ x ∈ K, Function.Periodic (fun θ => F (x, θ)) 1) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ∀ θ, |F (x, θ)| ≤ M := by
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc : IsCompact (K ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (hF.mono (fun z hz => ⟨hz.1, mem_univ _⟩))
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx θ
  obtain ⟨φ, hφ, heq⟩ := (hperiod x hx).exists_mem_Ico₀ (by norm_num) θ
  rw [heq]
  exact (hM (x, φ) ⟨hx, hφ.1, hφ.2.le⟩).trans (le_max_left _ _)

/-- The slow radial derivative of a periodic primitive, with the phase held fixed. -/
noncomputable def slowRadial (Q : RadialParameter × ℝ → ℝ)
    (z : RadialParameter × ℝ) : ℝ :=
  RadialModulation.partialX (asRadialPrimitive Q) (z.1.1, z.1.2, z.2)

theorem slowRadial_smooth Q (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (slowRadial Q) := (((asRadialPrimitive_contDiff Q hQ).fderiv_right (by simp)).clm_apply contDiff_const : ContDiff ℝ ∞ (RadialModulation.partialX (asRadialPrimitive Q))).comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))

theorem slowRadial_eq_deriv Q (hQ : ContDiff ℝ ∞ Q)
    X η θ :
    slowRadial Q ((X, η), θ) = deriv (fun x => Q ((x, η), θ)) X := by
  have hg := (hasDerivAt_id X).prodMk
    ((hasDerivAt_const X η).prodMk (hasDerivAt_const X θ))
  exact (((asRadialPrimitive_contDiff Q hQ).differentiable (by simp)
    (X, η, θ)).hasFDerivAt.comp_hasDerivAt X hg).deriv.symm

/-- Differentiation in the slow radius preserves phase periodicity. -/
theorem slowRadial_periodic Q (hQ : ContDiff ℝ ∞ Q)
    (hperiod : ∀ p, Function.Periodic (fun θ => Q (p, θ)) 1) p :
    Function.Periodic (fun θ => slowRadial Q (p, θ)) 1 := by simp_all [slowRadial_eq_deriv Q hQ, slowRadial_eq_deriv]

variable {a m p₁ p₂ : RadialParameter → ℝ} {K B : Set RadialParameter}

noncomputable def angularErrorFactor (r : TrueConeRealization a m p₁ p₂ K B)
    (z : RadialParameter × ℝ) : ℝ :=
  -2 * z.1.1 * slowRadial r.angularPrimitive z

/-- A smooth error factor at inverse frequency zero. -/
noncomputable def axialErrorFactor (r : TrueConeRealization a m p₁ p₂ K B)
    (E : RadialParameter → ℝ) (z : (ℝ × RadialParameter) × ℝ) : ℝ :=
  -r.signedAxialLoop (z.1.2, z.2) * r.angularPrimitive (z.1.2, z.2) *
      StressActivation.meanExp (-z.1.1 * r.angularPrimitive (z.1.2, z.2)) -
    (2 * z.1.2.1 * slowRadial (r.axialPrimitive E) (z.1.2, z.2) / E z.1.2) *
      exp (-z.1.1 * r.angularPrimitive (z.1.2, z.2))

/-- Exact factorization of both errors in genuine realized shears. -/
theorem realized_shears_factor
    (r : TrueConeRealization a m p₁ p₂ K B) E U
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    n (hn : n ≠ 0) p (hp : p ∈ K)
    (hX : p.1 ≠ 0) (hE0 : E p ≠ 0)
    (haNom : a p = angularShear E p)
    (hbNom : a p * m p = signedAxialShear E U p) :
    (angularShear (fun q => realizedE r E n q.1 q.2) p -
        r.angularLoop (p, n * log p.1) =
      (1 / n) * angularErrorFactor r (p, n * log p.1)) ∧
    (signedAxialShear (fun q => realizedE r E n q.1 q.2)
        (fun q => realizedU r E U n q.1 q.2) p -
        r.signedAxialLoop (p, n * log p.1) =
      (1 / n) * axialErrorFactor r E ((1 / n, p), n * log p.1)) := by
  have hB : -a p * m p =
      2 * p.1 * deriv (fun x => U (x, p.2)) p.1 / E p := by
    change a p * m p = -(2 * p.1 * deriv (fun x => U (x, p.2)) p.1 / E p) at hbNom
    linarith
  have hA := realized_shears_exact r E U ha hm hp₂ hE hU n p.1 p.2 hn hX hE0 hp
    haNom hB
  constructor
  · change (1 - 2 * p.1 * deriv (realizedE r E n · p.2) p.1 /
      realizedE r E n p.1 p.2) - _ = _
    rw [hA.1]
    unfold angularErrorFactor slowRadial
    ring
  · change -(2 * p.1 * deriv (realizedU r E U n · p.2) p.1 /
      realizedE r E n p.1 p.2) - _ = _
    rw [hA.2]
    rw [(show 2 * p.1 * RadialModulation.partialX
        (asRadialPrimitive (r.axialPrimitive E)) (p.1, p.2, n * log p.1) /
        (n * E p) =
      (2 * p.1 * slowRadial (r.axialPrimitive E) (p, n * log p.1) / E p) / n by
        simp [slowRadial, div_eq_mul_inv, mul_inv_rev]
        ring), (fun (C D A n : ℝ) ↦ show -((-C + D / n) / exp (A / n)) - C =
        (1 / n) * (-C * A * StressActivation.meanExp (-(1 / n) * A) -
          D * exp (-(1 / n) * A)) by
        have he : -(A / n) = -(1 / n) * A := by ring
        calc
          _ = C * (exp (-(1 / n) * A) - 1) -
              (1 / n) * D * exp (-(1 / n) * A) := by
            rw [← he, exp_neg]
            ring
          _ = _ := by rw [StressActivation.exp_sub_one]; ring)]
    rfl

/-- The axial error factor is continuous even at inverse frequency zero. -/
theorem axialErrorFactor_continuousOn
    (r : TrueConeRealization a m p₁ p₂ K B) E
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (haK : ∀ p ∈ K, 0 < a p)
    (hE0 : ∀ p ∈ K, E p ≠ 0) :
    ContinuousOn (axialErrorFactor r E) ((Icc (0 : ℝ) 1 ×ˢ K) ×ˢ (univ : Set ℝ)) := by
  have hp := r.primitives_smooth E ha hm hp₂ hE
  have hB : Continuous (fun z : (ℝ × RadialParameter) × ℝ => (z.1.2, z.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hA := hp.1.continuous.comp hB
  have hAX := (slowRadial_smooth _ hp.2).continuous.comp hB
  have ht : Continuous (fun z : (ℝ × RadialParameter) × ℝ =>
      -z.1.1 * r.angularPrimitive (z.1.2, z.2)) :=
    (continuous_fst.comp continuous_fst).neg.mul hA
  exact (((((r.loop_smooth ha hm hp₂).2.continuousOn).comp hB.continuousOn (fun z hz => ⟨haK z.1.2 hz.1.2, mem_univ _⟩) : ContinuousOn (fun z => r.signedAxialLoop (z.1.2, z.2)) ((Icc (0 : ℝ) 1 ×ˢ K) ×ˢ (univ : Set ℝ))).neg.mul hA.continuousOn).mul
    (StressActivation.meanExp_smooth.continuous.comp ht).continuousOn).sub
      (((continuousOn_const.mul (continuous_fst.comp
        (continuous_snd.comp continuous_fst)).continuousOn).mul hAX.continuousOn).div
        (hE.continuous.comp (continuous_snd.comp continuous_fst) : Continuous (fun z : (ℝ × RadialParameter) × ℝ => E z.1.2)).continuousOn (fun z hz => hE0 z.1.2 hz.1.2) |>.mul
          (continuous_exp.comp ht).continuousOn)

/-- Both actual shears differ from their prescribed loop values by `C/n`.
No derivative estimate for the modulated profiles is assumed. -/
theorem realized_shears_uniform_bound
    (r : TrueConeRealization a m p₁ p₂ K B) E U
    (hK : IsCompact K)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (haK : ∀ p ∈ K, 0 < a p) (hX : ∀ p ∈ K, p.1 ≠ 0)
    (hE0 : ∀ p ∈ K, E p ≠ 0)
    (haNom : ∀ p ∈ K, a p = angularShear E p)
    (hbNom : ∀ p ∈ K, a p * m p = signedAxialShear E U p) :
    ∃ C, 0 ≤ C ∧ ∀ n, 1 ≤ n → ∀ p ∈ K,
      |angularShear (fun q => realizedE r E n q.1 q.2) p -
        r.angularLoop (p, n * log p.1)| ≤ C / n ∧
      |signedAxialShear (fun q => realizedE r E n q.1 q.2)
        (fun q => realizedU r E U n q.1 q.2) p -
        r.signedAxialLoop (p, n * log p.1)| ≤ C / n := by
  have hp := r.primitives_smooth E ha hm hp₂ hE
  have hC := fun p => (r.primitives_periodic E ha hm hp₂ p).1
  have hG := fun p => (r.primitives_periodic E ha hm hp₂ p).2
  have hD := slowRadial_periodic _ hp.1 hC
  have hF := slowRadial_periodic _ hp.2 hG
  have hca : Continuous (angularErrorFactor r) :=
    (continuous_const.mul (continuous_fst.comp continuous_fst)).mul
      (slowRadial_smooth _ hp.1).continuous
  obtain ⟨CA, hCA, hba⟩ := compact_periodic_bound hK (angularErrorFactor r)
    hca.continuousOn (by intro p _ θ; simp [angularErrorFactor, hD p θ])
  obtain ⟨CC, hCC, hbc⟩ := compact_periodic_bound (isCompact_Icc.prod hK)
    (axialErrorFactor r E) (axialErrorFactor_continuousOn r E ha hm hp₂ hE haK hE0)
    (by
      intro z hz θ
      simp [axialErrorFactor, (r.loop_periods_means z.2 (haK z.2 hz.2)).2.1 θ,
        hC z.2 θ, hF z.2 θ])
  refine ⟨max CA CC, hCA.trans (le_max_left _ _), ?_⟩
  intro n hn p hpK
  have hB : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hA : 1 / n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hB.le, (div_le_one hB).2 hn⟩
  have he := realized_shears_factor r E U ha hm hp₂ hE hU n hB.ne' p hpK
    (hX p hpK) (hE0 p hpK) (haNom p hpK) (hbNom p hpK)
  rw [he.1, he.2, abs_mul, abs_mul, abs_of_nonneg hA.1]
  constructor
  · calc
      _ ≤ (1 / n) * CA := mul_le_mul_of_nonneg_left (hba p hpK _) hA.1
      _ ≤ (1 / n) * max CA CC := mul_le_mul_of_nonneg_left (le_max_left _ _) hA.1
      _ = _ := by ring
  · calc
      _ ≤ (1 / n) * CC := mul_le_mul_of_nonneg_left (hbc (1 / n, p) ⟨hA, hpK⟩ _) hA.1
      _ ≤ (1 / n) * max CA CC := mul_le_mul_of_nonneg_left (le_max_right _ _) hA.1
      _ = _ := by ring

/-- The two stocks and two signed shears before conversion to `(P,J,v)`. -/
abbrev StockShearDatum := (ℝ × ℝ) × (ℝ × ℝ)

noncomputable def coneCoordinates (z : StockShearDatum) : UniformCone.ConeDatum :=
  (z.1.1 + z.1.2 * (z.2.2 / z.2.1),
    z.1.2 - z.1.1 * (z.2.2 / z.2.1),
    z.2.1 * (1 + (z.2.2 / z.2.1) ^ 2))

noncomputable def stockShearCone : Set StockShearDatum :=
  {z | TrueConeLoop.InTrueCone z.1.1 z.1.2 z.2.1 z.2.2}

/-- Openness is inherited from the already verified exact root cone. -/
theorem isOpen_stockShearCone : IsOpen stockShearCone := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact Filter.inter_mem ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds hz.1 : {w | 0 < w.2.1} ∈ 𝓝 z) (((fun {z : StockShearDatum} (hz : z.2.1 ≠ 0) ↦ show ContinuousAt coneCoordinates z by
        have ht : ContinuousAt (fun w => w.2.2 / w.2.1) z :=
          continuousAt_snd.snd.div continuousAt_snd.fst hz
        exact (continuousAt_fst.fst.add (continuousAt_fst.snd.mul ht)).prodMk
          ((continuousAt_fst.snd.sub (continuousAt_fst.fst.mul ht)).prodMk
            (continuousAt_snd.fst.mul (continuousAt_const.add (ht.pow 2))))) (ne_of_gt hz.1))
      (UniformCone.isOpen_trueCone.mem_nhds hz.2) : {w | coneCoordinates w ∈ UniformCone.trueCone} ∈ 𝓝 z)

/-- A compact periodic loop has a single tolerance in the original four
coordinates, including stock errors and both shear errors. -/
theorem compact_periodic_stockShear_stable {X} [TopologicalSpace X]
    p₁ p₂ A C {K : Set X} (hK : IsCompact K)
    (hp₁ : ContinuousOn p₁ K) (hp₂ : ContinuousOn p₂ K)
    (hA : ContinuousOn A (K ×ˢ (univ : Set ℝ)))
    (hC : ContinuousOn C (K ×ˢ (univ : Set ℝ)))
    (hAp : ∀ x ∈ K, Function.Periodic (fun θ => A (x, θ)) 1)
    (hCp : ∀ x ∈ K, Function.Periodic (fun θ => C (x, θ)) 1)
    (hcone : ∀ x ∈ K, ∀ θ, TrueConeLoop.InTrueCone (p₁ x) (p₂ x) (A (x, θ)) (C (x, θ))) :
    ∃ ρ, 0 < ρ ∧ ∀ x ∈ K, ∀ θ q₁ q₂ A' C',
      |q₁ - p₁ x| ≤ ρ → |q₂ - p₂ x| ≤ ρ →
      |A' - A (x, θ)| ≤ ρ → |C' - C (x, θ)| ≤ ρ →
      TrueConeLoop.InTrueCone q₁ q₂ A' C' := by
  let F : X × ℝ → StockShearDatum := fun z => ((p₁ z.1, p₂ z.1), (A z, C z))
  have hF : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 1) :=
    ((hp₁.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
      (hp₂.comp continuousOn_fst (fun _ hz => hz.1))).prodMk
        ((hA.mono (fun _ hz => ⟨hz.1, mem_univ _⟩)).prodMk
          (hC.mono (fun _ hz => ⟨hz.1, mem_univ _⟩)))
  have hB := (hK.prod isCompact_Icc).image_of_continuousOn hF
  have hI : F '' (K ×ˢ Icc (0 : ℝ) 1) ⊆ stockShearCone := by
    rintro z ⟨w, hw, rfl⟩
    exact hcone w.1 hw.1 w.2
  obtain ⟨ρ, hρ, hD⟩ := hB.exists_cthickening_subset_open isOpen_stockShearCone hI
  refine ⟨ρ, hρ, ?_⟩
  intro x hx θ q₁ q₂ A' C' hq₁ hq₂ hA' hC'
  have hG : Function.Periodic (fun φ => (A (x, φ), C (x, φ))) 1 := by
    intro φ
    exact Prod.ext (hAp x hx φ) (hCp x hx φ)
  obtain ⟨φ, hφ, heq⟩ := hG.exists_mem_Ico₀ (by norm_num) θ
  have hAE : A (x, θ) = A (x, φ) := congrArg Prod.fst heq
  have hCE : C (x, θ) = C (x, φ) := congrArg Prod.snd heq
  have hH : F (x, φ) ∈ F '' (K ×ˢ Icc (0 : ℝ) 1) :=
    mem_image_of_mem F ⟨hx, hφ.1, hφ.2.le⟩
  have hE : dist ((q₁, q₂), (A', C')) (F (x, φ)) ≤ ρ := by
    simpa [F, Prod.dist_eq, dist_eq, ← hAE, ← hCE] using
      max_le (max_le hq₁ hq₂) (max_le hA' hC')
  exact hD (Metric.mem_cthickening_of_dist_le ((q₁, q₂), (A', C'))
    (F (x, φ)) ρ (F '' (K ×ˢ Icc (0 : ℝ) 1)) hH hE)

/-- The tolerance is available for the actual loop selected from nominal
relaxed-cone data, without a true-cone assumption on those nominal shears. -/
theorem realized_loop_stable
    (r : TrueConeRealization a m p₁ p₂ K B) (hK : IsCompact K)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
    (haK : ∀ p ∈ K, 0 < a p)
    (hrelaxed : ∀ p ∈ K, TrueConeLoop.nominalSpeed (a p) (m p) <
      ConeAlgebra.coneBound (p₁ p + p₂ p * m p) (p₂ p - p₁ p * m p)) :
    ∃ ρ, 0 < ρ ∧ ∀ p ∈ K, ∀ θ q₁ q₂ A' C',
      |q₁ - p₁ p| ≤ ρ → |q₂ - p₂ p| ≤ ρ →
      |A' - r.angularLoop (p, θ)| ≤ ρ →
      |C' - r.signedAxialLoop (p, θ)| ≤ ρ →
      TrueConeLoop.InTrueCone q₁ q₂ A' C' := by
  have hs := r.loop_smooth ha hm hp₂
  exact compact_periodic_stockShear_stable p₁ p₂ r.angularLoop r.signedAxialLoop hK
    hp₁.continuous.continuousOn hp₂.continuous.continuousOn
    (hs.1.continuousOn.mono (fun z hz => ⟨haK z.1 hz.1, hz.2⟩))
    (hs.2.continuousOn.mono (fun z hz => ⟨haK z.1 hz.1, hz.2⟩))
    (fun p hp => (r.loop_periods_means p (haK p hp)).1)
    (fun p hp => (r.loop_periods_means p (haK p hp)).2.1)
    (r.loop_trueCone hrelaxed)

/-- One finite integer controls every later frequency. -/
theorem exists_integer_frequency C ε (hε : 0 < ε) :
    ∃ N, 0 < N ∧ ∀ n : ℕ, N ≤ n → 1 ≤ (n : ℝ) ∧ C / (n : ℝ) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C / ε))
  have hN1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNC : C < (N : ℝ) * ε := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hN)
  refine ⟨N, by exact_mod_cast (lt_trans zero_lt_one hN1), ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := hN1.le.trans hNn
  refine ⟨hn1, (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hn1)).2 ?_⟩
  nlinarith only [hε, hN, hNC, hn, hNn, hn1]

/-- Quotient perturbations controlled by a common positive denominator. -/
theorem quotient_perturbation_bound {μ M ε x y e f : ℝ}
    (hμ : 0 < μ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (he : μ ≤ e) (hf : μ ≤ f) (hx : |x| ≤ M)
    (hxy : |y - x| ≤ ε) (hef : |f - e| ≤ ε) :
    |y / f - x / e| ≤ (1 / μ + M / (μ * μ)) * ε := by
  have he0 : 0 < e := hμ.trans_le he
  have hf0 : 0 < f := hμ.trans_le hf
  have hid : y / f - x / e = (y - x) / f + x * (e - f) / (f * e) := by
    field_simp ; ring
  have hef' : |e - f| ≤ ε := by rwa [abs_sub_comm]
  have hden : μ * μ ≤ f * e := mul_le_mul hf he hμ.le hf0.le
  calc
    _ ≤ |(y - x) / f| + |x * (e - f) / (f * e)| := by rw [hid]; exact abs_add_le _ _
    _ = |y - x| / f + |x| * |e - f| / (f * e) := by
      simp [abs_div, abs_mul, abs_of_pos he0, abs_of_pos hf0]
    _ ≤ ε / μ + (M * ε) / (μ * μ) := (add_le_add (div_le_div₀ hε hxy hμ hf)
        (div_le_div₀ (mul_nonneg hM hε) (mul_le_mul hx hef' (abs_nonneg _) hM)
          (mul_pos hμ hμ) hden))
    _ = _ := by ring

/-- A small edit in field value and first radial derivatives produces a
small edit in both genuine shear quotients. -/
theorem shear_perturbation_bound {μ R M ε X E₀ E₁ EX₀ EX₁ UX₀ UX₁ : ℝ}
    (hμ : 0 < μ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hE₀ : μ ≤ E₀) (hE₁ : μ ≤ E₁) (hX : |X| ≤ R)
    (hEX : |EX₀| ≤ M) (hUX : |UX₀| ≤ M)
    (hEedit : |E₁ - E₀| ≤ ε) (hEXedit : |EX₁ - EX₀| ≤ ε)
    (hUXedit : |UX₁ - UX₀| ≤ ε) :
    |(1 - 2 * X * EX₁ / E₁) - (1 - 2 * X * EX₀ / E₀)| ≤
      (2 * R * (1 / μ + M / (μ * μ))) * ε ∧
    |-(2 * X * UX₁ / E₁) - -(2 * X * UX₀ / E₀)| ≤
      (2 * R * (1 / μ + M / (μ * μ))) * ε := by
  have hD : 0 ≤ (1 / μ + M / (μ * μ)) * ε := by positivity
  have hA := quotient_perturbation_bound hμ hM hε hE₀ hE₁ hEX hEXedit hEedit
  have hB := quotient_perturbation_bound hμ hM hε hE₀ hE₁ hUX hUXedit hEedit
  have hC : |-(2 * X)| ≤ 2 * R := by
    simpa [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      mul_le_mul_of_nonneg_left hX (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · have hid : (1 - 2 * X * EX₁ / E₁) - (1 - 2 * X * EX₀ / E₀) =
        -(2 * X) * (EX₁ / E₁ - EX₀ / E₀) := by ring
    rw [hid, abs_mul]
    calc
      _ ≤ (2 * R) * ((1 / μ + M / (μ * μ)) * ε) :=
        mul_le_mul hC hA (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have hid : -(2 * X * UX₁ / E₁) - -(2 * X * UX₀ / E₀) =
        -(2 * X) * (UX₁ / E₁ - UX₀ / E₀) := by ring
    rw [hid, abs_mul]
    calc
      _ ≤ (2 * R) * ((1 / μ + M / (μ * μ)) * ε) :=
        mul_le_mul hC hB (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- The genuine derivative with the parameter held fixed. -/
noncomputable def radialDerivative (E : RadialParameter → ℝ) (p : RadialParameter) : ℝ :=
  deriv (fun X => E (X, p.2)) p.1

theorem radialDerivative_smooth E (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ (radialDerivative E) := by
  have heq : radialDerivative E = fun p => fderiv ℝ E p (1, 0) := by
    funext p
    exact ((hE.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  rw [heq]
  exact (hE.fderiv_right (by simp)).clm_apply contDiff_const

/-- Compact smooth positive nominal fields have a uniform `C¹`-to-shear
estimate. The positive denominator after the edit is a conclusion. -/
theorem compact_shear_perturbation
    E U (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    {S} (hS : IsCompact S) (hpos : ∀ p ∈ S, 0 < E p) :
    ∃ δ C, 0 < δ ∧ 0 ≤ C ∧ ∀ (F V : RadialParameter → ℝ) (ε : ℝ),
      0 ≤ ε → ε ≤ δ →
      (∀ p ∈ S, |F p - E p| ≤ ε ∧
        |radialDerivative F p - radialDerivative E p| ≤ ε ∧
        |radialDerivative V p - radialDerivative U p| ≤ ε) →
      ∀ p ∈ S, δ ≤ F p ∧
        |angularShear F p - angularShear E p| ≤ C * ε ∧
        |signedAxialShear F V p - signedAxialShear E U p| ≤ C * ε := by
  obtain ⟨e, he, hF⟩ := IsCompact.exists_forall_le' hS hE.continuous.continuousOn hpos
  obtain ⟨R₀, hR₀⟩ := hS.exists_bound_of_continuousOn
    (continuous_fst.continuousOn : ContinuousOn (fun p => p.1) S)
  obtain ⟨ME, hME⟩ := hS.exists_bound_of_continuousOn
    (radialDerivative_smooth E hE).continuous.continuousOn
  obtain ⟨MU, hMU⟩ := hS.exists_bound_of_continuousOn
    (radialDerivative_smooth U hU).continuous.continuousOn
  let R := max R₀ 0
  let M := max (max ME MU) 0
  let δ := e / 2
  let C := 2 * R * (1 / δ + M / (δ * δ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR : 0 ≤ R := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro F V ε hε hεδ hH p hp
  obtain ⟨hA, hB, hD⟩ := hH p hp
  have hI : δ ≤ E p := by have := hF p hp; dsimp [δ]; linarith
  have hG : δ ≤ F p := by
    have := hF p hp
    have := (abs_le.1 hA).1
    dsimp [δ] at *
    linarith
  have hJ : |p.1| ≤ R := (hR₀ p hp).trans (le_max_left _ _)
  have hEd : |radialDerivative E p| ≤ M :=
    (hME p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hUd : |radialDerivative U p| ≤ M :=
    (hMU p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨hG, shear_perturbation_bound hδ hR hM hε hI hG hJ hEd hUd
    hA hB hD⟩

/-- Local agreement along the radial variable suffices for exact shear agreement. -/
theorem shears_eq_of_radial_eventuallyEq
    {E U F V} {p}
    (hE : (fun X => E (X, p.2)) =ᶠ[𝓝 p.1] (fun X => F (X, p.2)))
    (hU : (fun X => U (X, p.2)) =ᶠ[𝓝 p.1] (fun X => V (X, p.2))) :
    angularShear E p = angularShear F p ∧
      signedAxialShear E U p = signedAxialShear F V p := by simp [angularShear, signedAxialShear, hE.deriv_eq, hU.deriv_eq, and_self, hE.eq_of_nhds]

/-- The same four-coordinate tolerance applies to an ordinary compact
nominal true-cone patch (the constant periodic-loop case). -/
theorem nominal_stockShear_stable
    a m p₁ p₂ {S : Set RadialParameter} (hS : IsCompact S)
    (ha : ContinuousOn a S) (hm : ContinuousOn m S)
    (hp₁ : ContinuousOn p₁ S) (hp₂ : ContinuousOn p₂ S)
    (hcone : ∀ p ∈ S, TrueConeLoop.InTrueCone (p₁ p) (p₂ p) (a p) (a p * m p)) :
    ∃ ρ, 0 < ρ ∧ ∀ p ∈ S, ∀ q₁ q₂ A' C',
      |q₁ - p₁ p| ≤ ρ → |q₂ - p₂ p| ≤ ρ → |A' - a p| ≤ ρ → |C' - a p * m p| ≤ ρ →
      TrueConeLoop.InTrueCone q₁ q₂ A' C' := by
  have ha' : ContinuousOn (fun z => a z.1) (S ×ˢ (univ : Set ℝ)) :=
    ha.comp continuousOn_fst (fun _ hz => hz.1)
  have hm' : ContinuousOn (fun z => m z.1) (S ×ˢ (univ : Set ℝ)) :=
    hm.comp continuousOn_fst (fun _ hz => hz.1)
  obtain ⟨ρ, hρ, hA⟩ := compact_periodic_stockShear_stable p₁ p₂
    (a ·.1) (fun z => a z.1 * m z.1) hS hp₁ hp₂ ha' (ha'.mul hm')
      (by intro p _ θ; rfl) (by intro p _ θ; rfl) (fun p hp _ => hcone p hp)
  exact ⟨ρ, hρ, fun p hp q₁ q₂ A' C' => hA p hp 0 q₁ q₂ A' C'⟩

namespace Localized

open ProfileHistories StressActivation

noncomputable def historyIndex : HistoryRow → Fin 5
  | .mass => 0
  | .angular => 1
  | .transport => 2
  | .energy => 3
  | .pressure => 4

theorem profileHistory_eq_row {D} (P : Profiles D)
    row p :
    profileHistory P row p = ModulatedHistories.profileRows P p (historyIndex row) := by
  cases row <;> rfl

/-- Localization preserves the uniform field-value estimate, including at
all points outside the modulation window. -/
theorem fields_uniform_bound W
    (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    J (hJ : IsCompact J) :
    ∃ C, 0 ≤ C ∧ ∀ n, 1 ≤ n → ∀ X, ∀ η ∈ J,
      |ModulatedHistories.localizedF W r f n (X, η) - f (X, η)| ≤ C / n ∧
      |ModulatedHistories.localizedU W r E U n (X, η) - U (X, η)| ≤ C / n := by
  obtain ⟨Cf, _, hCf, _, hbf⟩ := realized_profiles_uniform_eta_jets r f U ha hm hp₂ hf hU
    (Icc W.left W.right) J isCompact_Icc hJ 0
  obtain ⟨_, Cu, _, hCu, hbu⟩ := realized_profiles_uniform_eta_jets r E U ha hm hp₂ hE hU
    (Icc W.left W.right) J isCompact_Icc hJ 0
  refine ⟨max Cf Cu, hCf.trans (le_max_left _ _), ?_⟩
  intro n hn X η hη
  have hn0 : 0 ≤ n := le_trans zero_le_one hn
  by_cases hX : X ∈ Ioc W.left W.right
  · have hX' : X ∈ Icc W.left W.right := ⟨hX.1.le, hX.2⟩
    have hf' := (hbf n hn X hX' η hη).1
    have hu' := (hbu n hn X hX' η hη).2
    simp only [iteratedDeriv_zero] at hf' hu'
    simpa only [ModulatedHistories.localizedF, ModulatedHistories.localizedU,
      ModulatedHistories.splice, ite_eq_left hX, ModulatedHistories.rawF, ModulatedHistories.rawU] using
      And.intro (hf'.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn0))
        (hu'.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn0))
  · simp only [ModulatedHistories.localizedF, ModulatedHistories.localizedU,
      ModulatedHistories.splice, ite_eq_right hX, sub_self, abs_zero, and_self]
    exact div_nonneg (hCf.trans (le_max_left _ _)) hn0

theorem splice_eventuallyEq W (base actual : Field)
    {p} (hp : p.1 ∈ Icc W.left W.right)
    (hleft : p.1 = W.left → actual =ᶠ[𝓝 p] base)
    (hright : p.1 = W.right → actual =ᶠ[𝓝 p] base) :
    ModulatedHistories.splice W base actual =ᶠ[𝓝 p] actual := by
  by_cases hl : p.1 = W.left
  · filter_upwards [hleft hl] with q hq
    exact (ModulatedHistories.splice_eq_of_eq W hq).trans hq.symm
  by_cases hr : p.1 = W.right
  · filter_upwards [hright hr] with q hq
    exact (ModulatedHistories.splice_eq_of_eq W hq).trans hq.symm
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds (⟨lt_of_le_of_ne hp.1 (Ne.symm hl), lt_of_le_of_ne hp.2 hr⟩ : p.1 ∈ Ioo W.left W.right)] with q hq
  exact ite_eq_left ⟨hq.1, hq.2.le⟩

/-- The actual localized physical fields agree locally with the raw
realized fields, including at the boundary collars. -/
theorem physical_profile_germs {D} W
    (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hBK : B ⊆ K)
    (J : Set ℝ) (hends : ∀ η ∈ J, (W.left, η) ∈ B ∧ (W.right, η) ∈ B)
    n (P : Profiles D)
    (hPf : P.f = ModulatedHistories.localizedF W r f n)
    (hPU : P.U = ModulatedHistories.localizedU W r E U n)
    {p} (hp : p.1 ∈ Icc W.left W.right) (hη : p.2 ∈ J)
    (hphys : E =ᶠ[𝓝 p] fun q => sqrt (2 * q.1) * f q) :
    (P.E =ᶠ[𝓝 p] fun q => realizedE r E n q.1 q.2) ∧
      (P.U =ᶠ[𝓝 p] fun q => realizedU r E U n q.1 q.2) := by
  have hC : (ModulatedHistories.localizedF W r f n =ᶠ[𝓝 p] ModulatedHistories.rawF r f n) ∧
      (ModulatedHistories.localizedU W r E U n =ᶠ[𝓝 p] ModulatedHistories.rawU r E U n) := by
    obtain ⟨V, hV, hBV, hz⟩ := r.boundary_vanishing E ha hm hBK
    have hA : p.1 = W.left ∨ p.1 = W.right →
        (ModulatedHistories.rawF r f n =ᶠ[𝓝 p] f) ∧
        (ModulatedHistories.rawU r E U n =ᶠ[𝓝 p] U) := by
      intro hD
      have hpB : p ∈ B := by aesop
      have hb : ∀ᶠ q in 𝓝 p, ModulatedHistories.rawF r f n q = f q ∧
          ModulatedHistories.rawU r E U n q = U q := by
        filter_upwards [hV.mem_nhds (hBV hpB)] with q hq
        exact (show ∀ q ∈ V, ModulatedHistories.rawF r f n q = f q ∧
        ModulatedHistories.rawU r E U n q = U q by
            intro q hq
            have hB := hz q hq (n * log q.1)
            simp [ModulatedHistories.rawF, ModulatedHistories.rawU, realizedE, realizedU,
              RadialModulation.modulatedE, RadialModulation.modulatedU, RadialModulation.phasePoint,
              asRadialPrimitive, Prod.eta, hB.1, hB.2, zero_div, exp_zero,
              mul_one, add_zero, and_self]) q hq
      exact ⟨hb.mono (fun _ h => h.1), hb.mono (fun _ h => h.2)⟩
    exact ⟨splice_eventuallyEq W f (ModulatedHistories.rawF r f n) hp
        (fun hl => (hA (Or.inl hl)).1) (fun hr => (hA (Or.inr hr)).1),
      splice_eventuallyEq W U (ModulatedHistories.rawU r E U n) hp
        (fun hl => (hA (Or.inl hl)).2) (fun hr => (hA (Or.inr hr)).2)⟩
  have hEj : P.E =ᶠ[𝓝 p] fun q => realizedE r E n q.1 q.2 := by
    filter_upwards [hC.1, hphys] with q hq hEq
    change sqrt (2 * q.1) * P.f q = _
    rw [hPf, hq]
    exact ModulatedHistories.rawF_physical r f E n q.1 q.2 hEq
  have hUj : P.U =ᶠ[𝓝 p] fun q => realizedU r E U n q.1 q.2 := by aesop
  exact ⟨hEj, hUj⟩

theorem physical_after_window_agreement {D} W
    (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (hBK : B ⊆ K) (J : Set ℝ)
    (hends : ∀ η ∈ J, (W.left, η) ∈ B ∧ (W.right, η) ∈ B)
    n (P : Profiles D)
    (hPf : P.f = ModulatedHistories.localizedF W r f n)
    (hPU : P.U = ModulatedHistories.localizedU W r E U n)
    {p} (hp : W.right ≤ p.1) (hη : p.2 ∈ J)
    (hphys : E =ᶠ[𝓝 p] fun q => sqrt (2 * q.1) * f q) :
    (P.E =ᶠ[𝓝 p] E) ∧ (P.U =ᶠ[𝓝 p] U) := by
  have hC : (ModulatedHistories.localizedF W r f n =ᶠ[𝓝 p] f) ∧
      (ModulatedHistories.localizedU W r E U n =ᶠ[𝓝 p] U) := by
    by_cases hA : W.right < p.1
    · have hn : {q | W.right < q.1} ∈ 𝓝 p :=
              (isOpen_lt continuous_const continuous_fst).mem_nhds hA
      constructor <;> filter_upwards [hn] with q hq
      · exact ModulatedHistories.splice_eq_after W f _ hq
      · exact ModulatedHistories.splice_eq_after W U _ hq
    · have heq : p.1 = W.right := (le_of_not_gt hA).antisymm hp
      have hpB : p ∈ B := by simpa [← heq, Prod.eta] using (hends p.2 hη).2
      obtain ⟨Ω, V, _, _, hV, hBV, _, hB⟩ :=
        ModulatedHistories.exists_smooth_localization W r f E U ha hm hp₂ hf hE hU J hBK hends
      constructor <;> filter_upwards [hV.mem_nhds (hBV hpB)] with q hq
      · exact (hB n q hq).1
      · exact (hB n q hq).2
  constructor
  · filter_upwards [hC.1, hphys] with q hq hEq
    change sqrt (2 * q.1) * P.f q = E q
    rw [hPf, hq, hEq]
  · simpa [hPU] using hC.2

/-- The localized `Profiles` family used by the cone theorems is actually
constructed from the modulation and one common axis-pressure function. -/
theorem exists_profile_family W
    (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field) P0
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (hP0 : ContDiff ℝ ∞ P0) J (hBK : B ⊆ K)
    (hends : ∀ η ∈ J, (W.left, η) ∈ B ∧ (W.right, η) ∈ B) :
    ∃ (Ω : Set ℝ) (hΩ : IsOpen Ω), J ⊆ Ω ∧
      ∃ P : ℝ → Profiles (ModulatedHistories.stripDomain Ω hΩ),
        (∀ n, (P n).f = ModulatedHistories.localizedF W r f n ∧
          (P n).U = ModulatedHistories.localizedU W r E U n ∧ (P n).pressure0 = P0) ∧
        ∃ V : Set Point, IsOpen V ∧ B ⊆ V ∧
          ∀ n, ∀ p ∈ V, (P n).f p = f p ∧ (P n).U p = U p := by
  obtain ⟨Ω, V, hΩ, hJΩ, hV, hBV, hA, hB⟩ :=
    ModulatedHistories.exists_smooth_localization W r f E U ha hm hp₂ hf hE hU J hBK hends
  let P : ℝ → Profiles (ModulatedHistories.stripDomain Ω hΩ) := fun n =>
    ModulatedHistories.profiles Ω hΩ (ModulatedHistories.localizedF W r f n)
      (ModulatedHistories.localizedU W r E U n) P0 (hA n).1 (hA n).2 hP0.contDiffOn
  exact ⟨Ω, hΩ, hJΩ, P, (fun _ => ⟨rfl, rfl, rfl⟩), V, hV, hBV, hB⟩

end Localized

namespace Repaired

open ProfileHistories StressActivation

/-- The actual physical correction, retaining the existing axis pressure. -/
noncomputable def profileRepair {D : RadialDomain} (P : Profiles D)
    (patch : FiveProfileMoments.Patch) (A : ℝ → ℝ) (c : ℝ → ModulatedHistories.Coeff)
    (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c) : Profiles D where
  f := ModulatedHistories.applyRepairF patch A c P.f
  U := ModulatedHistories.applyRepairU patch A c P.U
  f_smooth := P.f_smooth.add (ModulatedHistories.editF_contDiff patch A c hA hc).contDiffOn
  U_smooth := P.U_smooth.add (ModulatedHistories.editU_contDiff patch A c hA hc).contDiffOn
  pressure0 := P.pressure0
  pressure0_smooth := P.pressure0_smooth

noncomputable def rowsEta {D : RadialDomain} (P : Profiles D) (p : Point) : Fin 5 → ℝ :=
  ![parameterPartial P.M p, parameterPartial P.I p, parameterPartial P.J p,
    parameterPartial P.S p, parameterPartial P.pressure p]

theorem rows_hasDerivAt {D} (P : Profiles D) {p} (hp : p ∈ D.carrier) :
    HasDerivAt (fun η => ModulatedHistories.profileRows P (p.1, η)) (rowsEta P p) p.2 := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · exact parameterPartial_hasDerivAt D P.M_smooth hp
  · exact parameterPartial_hasDerivAt D P.I_smooth hp
  · exact parameterPartial_hasDerivAt D P.J_smooth hp
  · exact parameterPartial_hasDerivAt D P.S_smooth hp
  · exact parameterPartial_hasDerivAt D P.pressure_smooth hp

theorem profileHistory_eta_eq_row {D} (P : Profiles D)
    row p :
    parameterPartial (profileHistory P row) p = rowsEta P p (Localized.historyIndex row) := by
  cases row <;> rfl

/-- Vector bounds for the five actual history jets imply each actual
history/parameter-derivative bound needed by the stock estimate. -/
theorem rows_first_jet_bound {D D'} (P : Profiles D) (Q : Profiles D')
    {p} (hp : p ∈ D.carrier) (hp' : p ∈ D'.carrier) {J} {ε}
    (hjet : JetBounds.FiniteJetBound 1 (fun η =>
      ModulatedHistories.profileRows P (p.1, η) - ModulatedHistories.profileRows Q (p.1, η)) J ε)
    (hη : p.2 ∈ J) row :
    |profileHistory P row p - profileHistory Q row p| ≤ ε ∧
      |parameterPartial (profileHistory P row) p - parameterPartial (profileHistory Q row) p| ≤ ε := by
  have hv : ‖ModulatedHistories.profileRows P p - ModulatedHistories.profileRows Q p‖ ≤ ε :=
    hjet.norm_le hη
  have hd : ‖rowsEta P p - rowsEta Q p‖ ≤ ε := by
    have hA := ((rows_hasDerivAt P hp).fun_sub (rows_hasDerivAt Q hp')).deriv
    simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, hA] using
      hjet 1 le_rfl p.2 hη
  constructor
  · rw [Localized.profileHistory_eq_row, Localized.profileHistory_eq_row]
    exact (show |ModulatedHistories.profileRows P p (Localized.historyIndex row) -
      ModulatedHistories.profileRows Q p (Localized.historyIndex row)| ≤
        ‖ModulatedHistories.profileRows P p - ModulatedHistories.profileRows Q p‖ from
      by simpa [Pi.sub_apply, norm_eq_abs] using
        norm_le_pi_norm (ModulatedHistories.profileRows P p - ModulatedHistories.profileRows Q p)
          (Localized.historyIndex row)).trans hv
  · rw [profileHistory_eta_eq_row, profileHistory_eta_eq_row]
    exact (show |rowsEta P p (Localized.historyIndex row) - rowsEta Q p (Localized.historyIndex row)| ≤
        ‖rowsEta P p - rowsEta Q p‖ from by
      simpa [Pi.sub_apply, norm_eq_abs] using
        norm_le_pi_norm (rowsEta P p - rowsEta Q p) (Localized.historyIndex row)).trans hd

theorem radialDerivative_add (F G : Field) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : Point) : radialDerivative (fun q => F q + G q) p = radialDerivative F p + radialDerivative G p := deriv_fun_add
    ((hF.differentiable (by simp) p).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
    ((hG.differentiable (by simp) p).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))

/-- On a patch where the base profile is nominal, the actual physical
repair has exactly its prescribed additive value and derivative errors. -/
theorem field_difference_identities {D D'} (P : Profiles D) (Q : Profiles D')
    patch A c
    (hA : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ c)
    (hf : P.f = ModulatedHistories.applyRepairF patch A c Q.f)
    (hU : P.U = ModulatedHistories.applyRepairU patch A c Q.U)
    (E U : Field) (hE : ContDiff ℝ ∞ E) (hUs : ContDiff ℝ ∞ U)
    {p} (hp : 0 < p.1) (hbaseE : Q.E =ᶠ[𝓝 p] E) (hbaseU : Q.U =ᶠ[𝓝 p] U) :
    P.E p - E p = ModulatedHistories.editE patch A c p ∧
      radialDerivative P.E p - radialDerivative E p = radialDerivative (ModulatedHistories.editE patch A c) p ∧
      radialDerivative P.U p - radialDerivative U p = radialDerivative (ModulatedHistories.editU patch A c) p := by
  have hEg : P.E =ᶠ[𝓝 p] (fun q => E q + ModulatedHistories.editE patch A c q) := by
    have hn : {q | 0 < q.1} ∈ 𝓝 p :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hp
    filter_upwards [hbaseE, hn] with q hq hX
    have hs : sqrt (2 * q.1) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    calc
      P.E q = Q.E q + ModulatedHistories.editE patch A c q := by
        dsimp [Profiles.E]
        rw [hf]
        dsimp [ModulatedHistories.applyRepairF, ModulatedHistories.editF]
        field_simp
      _ = _ := by rw [hq]
  have hUg : P.U =ᶠ[𝓝 p] (fun q => U q + ModulatedHistories.editU patch A c q) := by
    filter_upwards [hbaseU] with q hq
    rw [hU, ModulatedHistories.applyRepairU, hq]
  have hB : Filter.Tendsto (fun X => (X, p.2)) (𝓝 p.1) (𝓝 p) :=
    continuousAt_id.prodMk continuousAt_const
  have hEd := (hEg.comp_tendsto hB).deriv_eq
  have hUd := (hUg.comp_tendsto hB).deriv_eq
  change radialDerivative P.E p = radialDerivative (fun q => E q + ModulatedHistories.editE patch A c q) p at hEd
  change radialDerivative P.U p = radialDerivative (fun q => U q + ModulatedHistories.editU patch A c q) p at hUd
  rw [radialDerivative_add E _ hE (ModulatedHistories.editE_contDiff patch A c hA hc) p] at hEd
  rw [radialDerivative_add U _ hUs (ModulatedHistories.editU_contDiff patch A c hA hc) p] at hUd
  exact ⟨by linarith [hEg.eq_of_nhds], by linarith, by linarith⟩

/-- The actual moment edit supplies a uniform first-radial-derivative
bound from its coefficient jet bound. No shear estimate is a premise. -/
theorem field_C1_bound patch J (hJ : IsCompact J)
    A (hA : ContDiff ℝ ∞ A) :
    ∃ C, 0 < C ∧ ∀ c, ContDiff ℝ ∞ c →
      ∀ ε, 0 ≤ ε → JetBounds.FiniteJetBound 1 c J ε →
      ∀ {D D' : RadialDomain} (P : Profiles D) (Q : Profiles D'),
      P.f = ModulatedHistories.applyRepairF patch A c Q.f →
      P.U = ModulatedHistories.applyRepairU patch A c Q.U →
      ∀ E U : Field, ContDiff ℝ ∞ E → ContDiff ℝ ∞ U → ∀ p,
      0 < p.1 → p.2 ∈ J → Q.E =ᶠ[𝓝 p] E → Q.U =ᶠ[𝓝 p] U →
      |P.E p - E p| ≤ C * ε ∧
        |radialDerivative P.E p - radialDerivative E p| ≤ C * ε ∧
        |radialDerivative P.U p - radialDerivative U p| ≤ C * ε := by
  obtain ⟨C, hC, hb⟩ := ModulatedHistories.physical_mixed_edits_bound patch J hJ A hA 1
  refine ⟨C, hC, ?_⟩
  intro c hc ε hε hF D D' P Q hf hU E U hE hUs p hp hη hB hD
  have hi := field_difference_identities P Q patch A c hA hc hf hU E U hE hUs hp hB hD
  rw [hi.1, hi.2.1, hi.2.2]
  have hv := (hb c hc ε hε hF p.2 hη 0 (by omega) 0 (by omega) p.1).2
  have hd := hb c hc ε hε hF p.2 hη 1 le_rfl 0 (by omega) p.1
  simpa [norm_iteratedFDeriv_zero, iteratedDeriv_zero, iteratedDeriv_one,
    norm_eq_abs, radialDerivative] using And.intro hv (And.intro hd.2 hd.1)

/-- The actual repaired profile data satisfy a uniform estimate before,
inside, and after the repair. The two contributions are the modulation
error and the coefficient size of this same physical repair. -/
theorem profile_data_bound W
    (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    patch (hgap : W.right < patch.left)
    A (hA : ContDiff ℝ ∞ A) J (hJ : IsCompact J) :
    ∃ δ C₁ C₂, 0 < δ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ n, 1 ≤ n →
      ∀ c, ContDiff ℝ ∞ c →
      ∀ ε, 0 ≤ ε → ε ≤ δ → JetBounds.FiniteJetBound 1 c J ε →
      ∀ {D D' : RadialDomain} (P : Profiles D) (Q : Profiles D'),
      P.f = ModulatedHistories.applyRepairF patch A c (ModulatedHistories.localizedF W r f n) →
      P.U = ModulatedHistories.applyRepairU patch A c (ModulatedHistories.localizedU W r E U n) →
      Q.f = f → Q.U = U → P.pressure0 = Q.pressure0 →
      ∀ p, 0 ≤ p.1 → p.2 ∈ J → p ∈ D.carrier → p ∈ D'.carrier →
      ‖ModulatedStockBounds.profileData P p - ModulatedStockBounds.profileData Q p‖ ≤ C₁ / n + C₂ * ε := by
  obtain ⟨δ, CH₁, CH₂, hδ, hI, hK, hC⟩ := ModulatedHistories.repaired_axisHistory_jets
    W r f E U ha hm hp₂ hf hE hU patch hgap A hA J hJ 1
  obtain ⟨Cf, hCf, hD⟩ := Localized.fields_uniform_bound W r f E U ha hm hp₂ hf hE hU J hJ
  obtain ⟨Ce, hCe, hH⟩ := ModulatedHistories.normalized_edits_eta_bound patch J hJ A hA 1
  refine ⟨δ, max Cf CH₁, max Ce CH₂, hδ, hI.trans_le (le_max_right _ _),
    hCe.trans_le (le_max_left _ _), ?_⟩
  intro n hn c hc ε hε hεδ hG D D' P Q hPf hPU hQf hQU hP0 p hX hη hp hp'
  have hn0 : 0 ≤ n := le_trans zero_le_one hn
  have hF := hD n hn p.1 p.2 hη
  have hB := hH c hc ε hε hG p.2 hη 0 (by omega) p.1
  simp [iteratedDeriv_zero] at hB
  have hfb : Cf / n + Ce * ε ≤ max Cf CH₁ / n + max Ce CH₂ * ε :=
    add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hn0)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  have hhb : CH₁ / n + CH₂ * ε ≤ max Cf CH₁ / n + max Ce CH₂ * ε :=
    add_le_add (div_le_div_of_nonneg_right (le_max_right _ _) hn0)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
  apply ModulatedStockBounds.profileData_error_bound P Q p (by positivity)
  · rw [hPf, hQf]
    change |ModulatedHistories.localizedF W r f n p + ModulatedHistories.editF patch A c p - f p| ≤ _
    calc
      _ = |(ModulatedHistories.localizedF W r f n p - f p) + ModulatedHistories.editF patch A c p| := by congr 1; ring
      _ ≤ |ModulatedHistories.localizedF W r f n p - f p| + |ModulatedHistories.editF patch A c p| := abs_add_le _ _
      _ ≤ Cf / n + Ce * ε := add_le_add hF.1 hB.1
      _ ≤ _ := hfb
  · rw [hPU, hQU]
    change |ModulatedHistories.localizedU W r E U n p + ModulatedHistories.editU patch A c p - U p| ≤ _
    calc
      _ = |(ModulatedHistories.localizedU W r E U n p - U p) + ModulatedHistories.editU patch A c p| := by congr 1; ring
      _ ≤ |ModulatedHistories.localizedU W r E U n p - U p| + |ModulatedHistories.editU patch A c p| := abs_add_le _ _
      _ ≤ Cf / n + Ce * ε := add_le_add hF.2 hB.2
      _ ≤ _ := hfb
  · intro row
    have hb := rows_first_jet_bound P Q hp hp' (show JetBounds.FiniteJetBound 1 (fun η =>
      ModulatedHistories.profileRows P (p.1, η) - ModulatedHistories.profileRows Q (p.1, η)) J
      (CH₁ / n + CH₂ * ε) by
        rw [(show (fun η => ModulatedHistories.profileRows P (p.1, η) -
            ModulatedHistories.profileRows Q (p.1, η)) = (fun η =>
            ModulatedHistories.axisHistory
              (ModulatedHistories.applyRepairF patch A c (ModulatedHistories.localizedF W r f n))
              (ModulatedHistories.applyRepairU patch A c (ModulatedHistories.localizedU W r E U n)) (p.1, η) -
            ModulatedHistories.axisHistory f U (p.1, η)) by
            funext η
            rw [ModulatedHistories.profileRows_sub P Q hP0, hPf, hPU, hQf, hQU])]
        exact hC n hn c hc ε hε hεδ hG p.1 hX) hη row
    exact ⟨hb.1.trans hhb, hb.2.trans hhb⟩

/-- Uniform stock estimates for a family of actual repaired profiles,
using only the proved coefficient size of the moment solver. -/
theorem profile_stocks_rate {D D'}
    W (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    patch (hgap : W.right < patch.left)
    A (hA : ContDiff ℝ ∞ A) J (hJ : IsCompact J)
    (c : ℝ → ℝ → ModulatedHistories.Coeff) (hc : ∀ n, ContDiff ℝ ∞ (c n))
    n₀ Cc (hCc : 0 ≤ Cc)
    (hcoeff : ∀ n, n₀ ≤ n → 1 ≤ n → JetBounds.FiniteJetBound 1 (c n) J (Cc / n))
    (P : ℝ → Profiles D) (Q : Profiles D')
    (hPf : ∀ n, (P n).f = ModulatedHistories.applyRepairF patch A (c n) (ModulatedHistories.localizedF W r f n))
    (hPU : ∀ n, (P n).U = ModulatedHistories.applyRepairU patch A (c n) (ModulatedHistories.localizedU W r E U n))
    (hQf : Q.f = f) (hQU : Q.U = U) (hP0 : ∀ n, (P n).pressure0 = Q.pressure0)
    T (hT : IsCompact T) (hTJ : ∀ p ∈ T, p.2 ∈ J)
    (hTD : T ⊆ D.carrier) (hTD' : T ⊆ D'.carrier)
    h (hX : ∀ p ∈ T, 0 < p.1) (hL : ∀ p ∈ T, NaturalAxisData.L h p.2 ≠ 0)
    (hpos : ∀ p ∈ T, 0 < Q.f p) :
    ∃ N : ℕ, ∃ C, 0 < N ∧ 0 ≤ C ∧ ∀ n, (N : ℝ) ≤ n → ∀ p ∈ T,
      0 < (P n).f p ∧
      |ActivationStocks.profileStockOne (P n) h p - ActivationStocks.profileStockOne Q h p| ≤ C / n ∧
      |ActivationStocks.profileStockTwo (P n) h p - ActivationStocks.profileStockTwo Q h p| ≤ C / n := by
  obtain ⟨δr, C₁, C₂, hδr, hC₁, hC₂, hK⟩ := profile_data_bound
    W r f E U ha hm hp₂ hf hE hU patch hgap A hA J hJ
  obtain ⟨δs, Cs, hδs, hCs, hH⟩ := ModulatedStockBounds.profile_stocks_lipschitz
    Q h hT hTD' hX hL hpos
  let Ddata := C₁ + C₂ * Cc
  have hF : 0 ≤ Ddata := by dsimp [Ddata]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max n₀ (max (Cc / δr) (Ddata / δs))))
  have hN1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  refine ⟨N, Cs * Ddata, by exact_mod_cast (lt_trans zero_lt_one hN1), mul_nonneg hCs hF, ?_⟩
  intro n hn p hp
  have hn1 : 1 ≤ n := hN1.le.trans hn
  have hB : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hnr : n₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans (hN.le.trans hn)
  have hC : Cc / n ≤ δr := by
    apply (div_le_iff₀ hB).2
    have hb : Cc / δr ≤ n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hN.le.trans hn)
    have := (div_le_iff₀ hδr).1 hb
    linarith
  have hD : Ddata / n ≤ δs := by
    apply (div_le_iff₀ hB).2
    have hb : Ddata / δs ≤ n :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hN.le.trans hn)
    have := (div_le_iff₀ hδs).1 hb
    linarith
  have hG := hK n hn1 (c n) (hc n) (Cc / n) (div_nonneg hCc hB.le) hC
    (hcoeff n hnr hn1) (P n) Q (hPf n) (hPU n) hQf hQU (hP0 n) p (hX p hp).le
    (hTJ p hp) (hTD hp) (hTD' hp)
  have hd : ‖ModulatedStockBounds.profileData (P n) p - ModulatedStockBounds.profileData Q p‖ ≤ Ddata / n := by
    convert! hG using 1
    dsimp [Ddata]
    ring
  obtain ⟨hI, hs₁, hs₂⟩ := hH (P n) p hp (hTD hp) (hd.trans hD)
  refine ⟨hI, ?_, ?_⟩
  · exact (hs₁.trans (mul_le_mul_of_nonneg_left hd hCs)).trans_eq (by ring)
  · exact (hs₂.trans (mul_le_mul_of_nonneg_left hd hCs)).trans_eq (by ring)

/-- The actual nonlinear five-row solve and the actual modulation allow
one finite integer frequency with the true cone throughout the loop and
following nominal patch. All five histories are restored exactly after
the repair, and every radial germ outside its support is unchanged. -/
theorem exists_with_moment_repair {D D'}
    W (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field)
    (hK : IsCompact K) (hKW : ∀ p ∈ K, p.1 ∈ Icc W.left W.right)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
    (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (haK : ∀ p ∈ K, 0 < a p)
    (S : Set Point) (hS : IsCompact S) (hSW : ∀ p ∈ S, W.right ≤ p.1)
    (haNom : ∀ p ∈ K ∪ S, a p = angularShear E p)
    (hbNom : ∀ p ∈ K ∪ S, a p * m p = signedAxialShear E U p)
    (hrelaxed : ∀ p ∈ K, TrueConeLoop.nominalSpeed (a p) (m p) <
      ConeAlgebra.coneBound (p₁ p + p₂ p * m p) (p₂ p - p₁ p * m p))
    (hScone : ∀ p ∈ S, TrueConeLoop.InTrueCone (p₁ p) (p₂ p) (a p) (a p * m p))
    (P : ℝ → Profiles D) (Q : Profiles D')
    (hPf : ∀ n, (P n).f = ModulatedHistories.localizedF W r f n)
    (hPU : ∀ n, (P n).U = ModulatedHistories.localizedU W r E U n)
    (hQf : Q.f = f) (hQU : Q.U = U) (hP0 : ∀ n, (P n).pressure0 = Q.pressure0)
    J (hJ : IsCompact J) (hTJ : ∀ p ∈ K ∪ S, p.2 ∈ J)
    (hTD : K ∪ S ⊆ D.carrier) (hTD' : K ∪ S ⊆ D'.carrier)
    h (hL : ∀ p ∈ K ∪ S, NaturalAxisData.L h p.2 ≠ 0)
    (hpos : ∀ p ∈ K ∪ S, 0 < Q.f p)
    (hstock₁ : ∀ p ∈ K ∪ S, p₁ p = ActivationStocks.profileStockOne Q h p)
    (hstock₂ : ∀ p ∈ K ∪ S, p₂ p = ActivationStocks.profileStockTwo Q h p)
    (hBK : B ⊆ K) (hends : ∀ η ∈ J, (W.left, η) ∈ B ∧ (W.right, η) ∈ B)
    (hphys : ∀ p ∈ K ∪ S, E =ᶠ[𝓝 p] fun q => sqrt (2 * q.1) * f q)
    patch (hgap : W.right < patch.left)
    A G hA (hG : ContDiff ℝ ∞ G) (hApos : ∀ η, 0 < A η)
    (hwindow : Icc W.left W.right ×ˢ J ⊆ K)
    (hfollowing : Icc W.right patch.right ×ˢ J ⊆ S)
    b (hb : FiveProfileMoments.GoodExponent b)
    (hpatchU : ∀ η ∈ J, ∀ X ∈ Ioo patch.left patch.right, U (X, η) = G η)
    (hpatchE : ∀ η ∈ J, ∀ X ∈ Ioo patch.left patch.right,
      sqrt (2 * X) * f (X, η) = A η * X ^ b) :
    ∃ (N : ℕ) (c : ℝ → ModulatedHistories.Coeff) (hc : ContDiff ℝ ∞ c), 0 < N ∧
      let R := profileRepair (P N) patch A c hA hc
      (∀ p ∈ Icc W.left patch.right ×ˢ J, 0 < R.f p ∧ TrueConeLoop.InTrueCone (ActivationStocks.profileStockOne R h p)
        (ActivationStocks.profileStockTwo R h p) (angularShear R.E p) (signedAxialShear R.E R.U p)) ∧
      (∀ η ∈ J, ∀ X, patch.right ≤ X →
        ModulatedHistories.profileRows R (X, η) = ModulatedHistories.profileRows Q (X, η)) ∧
      (∀ p, p.1 ∉ Ioo patch.left patch.right →
        R.E p = (P N).E p ∧ R.U p = (P N).U p ∧
        angularShear R.E p = angularShear (P N).E p ∧
        signedAxialShear R.E R.U p = signedAxialShear (P N).E (P N).U p) := by
  obtain ⟨N₀, Cc, hN₀, hCc, hT⟩ := ModulatedHistories.actual_repair_family
    W r f E U ha hm hp₂ hf hE hU patch b hb J hJ A G hA hG hApos 1
  choose c₀ V hc₀ hV hJV hA6 hA8 using hT
  let c : ℝ → ℝ → ModulatedHistories.Coeff := fun n =>
    if hn : N₀ ≤ n then c₀ n hn else fun _ => 0
  have hc (n : ℝ) : ContDiff ℝ ∞ (c n) := by
    dsimp [c]
    split_ifs with hn
    · exact hc₀ n hn
    · exact contDiff_const
  have hD : ∀ n, N₀ ≤ n → 1 ≤ n → JetBounds.FiniteJetBound 1 (c n) J (Cc / n) := by
    intro n hn _
    simpa [c, dite_eq_left hn] using hA8 n hn
  have profiles_trueCone {D D' : RadialDomain}
      (W : ModulatedHistories.Window) (r : TrueConeRealization a m p₁ p₂ K B) (f E U : Field)
      (hK : IsCompact K) (hKW : ∀ p ∈ K, p.1 ∈ Icc W.left W.right)
      (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
      (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
      (hf : ContDiff ℝ ∞ f) (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
      (haK : ∀ p ∈ K, 0 < a p)
      (S : Set Point) (hS : IsCompact S) (hSW : ∀ p ∈ S, W.right ≤ p.1)
      (haNom : ∀ p ∈ K ∪ S, a p = angularShear E p)
      (hbNom : ∀ p ∈ K ∪ S, a p * m p = signedAxialShear E U p)
      (hrelaxed : ∀ p ∈ K, TrueConeLoop.nominalSpeed (a p) (m p) <
        ConeAlgebra.coneBound (p₁ p + p₂ p * m p) (p₂ p - p₁ p * m p))
      (hScone : ∀ p ∈ S, TrueConeLoop.InTrueCone (p₁ p) (p₂ p) (a p) (a p * m p))
      (P : ℝ → Profiles D) (Q : Profiles D')
      (hPf : ∀ n, (P n).f = ModulatedHistories.localizedF W r f n)
      (hPU : ∀ n, (P n).U = ModulatedHistories.localizedU W r E U n)
      (hQf : Q.f = f) (hQU : Q.U = U) (hP0 : ∀ n, (P n).pressure0 = Q.pressure0)
      (J : Set ℝ) (hJ : IsCompact J) (hTJ : ∀ p ∈ K ∪ S, p.2 ∈ J)
      (hTD : K ∪ S ⊆ D.carrier) (hTD' : K ∪ S ⊆ D'.carrier)
      (h : ℝ) (hL : ∀ p ∈ K ∪ S, NaturalAxisData.L h p.2 ≠ 0)
      (hpos : ∀ p ∈ K ∪ S, 0 < Q.f p)
      (hstock₁ : ∀ p ∈ K ∪ S, p₁ p = ActivationStocks.profileStockOne Q h p)
      (hstock₂ : ∀ p ∈ K ∪ S, p₂ p = ActivationStocks.profileStockTwo Q h p)
      (hBK : B ⊆ K) (hends : ∀ η ∈ J, (W.left, η) ∈ B ∧ (W.right, η) ∈ B)
      (hphys : ∀ p ∈ K ∪ S, E =ᶠ[𝓝 p] fun q => sqrt (2 * q.1) * f q)
      (patch : FiveProfileMoments.Patch) (hgap : W.right < patch.left)
      (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
      (c : ℝ → ℝ → ModulatedHistories.Coeff) (hc : ∀ n, ContDiff ℝ ∞ (c n))
      (n₀ Cc : ℝ) (hCc : 0 ≤ Cc)
      (hD : ∀ n, n₀ ≤ n → 1 ≤ n → JetBounds.FiniteJetBound 1 (c n) J (Cc / n)) :
      ∃ N, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ p ∈ K ∪ S,
        let R := profileRepair (P n) patch A (c n) hA (hc n)
        0 < R.f p ∧ TrueConeLoop.InTrueCone (ActivationStocks.profileStockOne R h p)
          (ActivationStocks.profileStockTwo R h p) (angularShear R.E p) (signedAxialShear R.E R.U p) := by
    let R : ℝ → Profiles D := fun n => profileRepair (P n) patch A (c n) hA (hc n)
    have hX : ∀ p ∈ K ∪ S, 0 < p.1 := by grind [W.left_pos.trans_le, W.left_pos]
    have hEp : ∀ p ∈ K ∪ S, 0 < E p := by
      intro p hp
      rw [(hphys p hp).eq_of_nhds]
      have hfp : 0 < f p := by rw [← hQf]; exact hpos p hp
      exact mul_pos (sqrt_pos.2 (by have := hX p hp; positivity)) hfp
    have hRf (n : ℝ) : (R n).f = ModulatedHistories.applyRepairF patch A (c n)
        (ModulatedHistories.localizedF W r f n) := by rw [← hPf n]; rfl
    have hRU (n : ℝ) : (R n).U = ModulatedHistories.applyRepairU patch A (c n)
        (ModulatedHistories.localizedU W r E U n) := by rw [← hPU n]; rfl
    obtain ⟨Ns, Cs, _, _, hsb⟩ := profile_stocks_rate W r f E U ha hm hp₂ hf hE hU patch hgap A hA
      J hJ c hc n₀ Cc hCc hD R Q hRf hRU hQf hQU hP0 (K ∪ S) (hK.union hS) hTJ
      hTD hTD' h hX hL hpos
    obtain ⟨Ce, hCe, heb⟩ := field_C1_bound patch J hJ A hA
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt n₀
    let M := max Ns N₀
    have hI : ∀ n, M ≤ n → 1 ≤ (n : ℝ) → ∀ p ∈ K ∪ S,
        |ActivationStocks.profileStockOne (R n) h p - p₁ p| ≤ Cs / n ∧
        |ActivationStocks.profileStockTwo (R n) h p - p₂ p| ≤ Cs / n := by
      intro n hn _ p hp
      have hns : (Ns : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left _ _) hn)
      have hs := (hsb n hns p hp).2
      simpa [hstock₁ p hp, hstock₂ p hp] using hs
    have hnb : ∀ n, M ≤ n → n₀ ≤ (n : ℝ) := by
      intro n hn
      exact hN₀.le.trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
    have hM : ∀ n, M ≤ n → 1 ≤ (n : ℝ) → ∀ p ∈ S,
        |(R n).E p - E p| ≤ (Ce * Cc) / n ∧
        |radialDerivative (R n).E p - radialDerivative E p| ≤ (Ce * Cc) / n ∧
        |radialDerivative (R n).U p - radialDerivative U p| ≤ (Ce * Cc) / n := by
      intro n hn hn1 p hp
      have hb := Localized.physical_after_window_agreement W r f E U ha hm hp₂ hf hE hU hBK J hends
        n (P n) (hPf n) (hPU n) (hSW p hp) (hTJ p (Or.inr hp)) (hphys p (Or.inr hp))
      have he := heb (c n) (hc n) (Cc / n) (div_nonneg hCc (by positivity))
        (hD n (hnb n hn) hn1) (R n) (P n) rfl rfl E U hE hU p (hX p (Or.inr hp))
        (hTJ p (Or.inr hp)) hb.1 hb.2
      simpa [mul_div_assoc] using he
    have hF : ∀ n, M ≤ n → ∀ p ∈ K,
        ((fun X => (R n).E (X, p.2)) =ᶠ[𝓝 p.1] fun X => realizedE r E n X p.2) ∧
        ((fun X => (R n).U (X, p.2)) =ᶠ[𝓝 p.1] fun X => realizedU r E U n X p.2) := by
      intro n _ p hp
      have hB0 : p.1 ∉ Ioo patch.left patch.right := by intro hx; linarith [(hKW p hp).2, hx.1]
      have hg := (fun {D : RadialDomain} (P : Profiles D)
     c
     hc {p : Point}
     (hp : p.1 ∉ Ioo patch.left patch.right) ↦ show ((fun X => (profileRepair P patch A c hA hc).E (X, p.2)) =ᶠ[𝓝 p.1] fun X => P.E (X, p.2)) ∧
     ((fun X => (profileRepair P patch A c hA hc).U (X, p.2)) =ᶠ[𝓝 p.1] fun X => P.U (X, p.2)) by
          have hg := ModulatedHistories.repair_preserves_radial_germ patch A c P.f P.U p.1 p.2 hp
          constructor
          · filter_upwards [hg.1] with X hX
            change sqrt (2 * X) * ModulatedHistories.applyRepairF patch A c P.f (X, p.2) = _
            rw [hX]
            rfl
          · exact hg.2) (P n) (c n) (hc n) hB0
      have hb := Localized.physical_profile_germs W r f E U ha hm hBK J hends n (P n) (hPf n) (hPU n)
        (hKW p hp) (hTJ p (Or.inl hp)) (hphys p (Or.inl hp))
      have hA3 : Filter.Tendsto (fun X => (X, p.2)) (𝓝 p.1) (𝓝 p) :=
        continuousAt_id.prodMk continuousAt_const
      exact ⟨hg.1.trans (hb.1.comp_tendsto hA3), hg.2.trans (hb.2.comp_tendsto hA3)⟩
    obtain ⟨Nc, hNc, hQ⟩ := (fun r (E U : RadialParameter → ℝ)
        hK
        ha hm
        hp₁ hp₂
        (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
        haK hX
        (hE0 : ∀ p ∈ K, E p ≠ 0)
        (haNom : ∀ p ∈ K, a p = angularShear E p)
        (hbNom : ∀ p ∈ K, a p * m p = signedAxialShear E U p)
        hrelaxed
        S (hS : IsCompact S) (hA7 : ∀ p ∈ S, 0 < E p)
        (haS : ∀ p ∈ S, a p = angularShear E p)
        (hbS : ∀ p ∈ S, a p * m p = signedAxialShear E U p)
        (hScone : ∀ p ∈ S, TrueConeLoop.InTrueCone (p₁ p) (p₂ p) (a p) (a p * m p))
        (F V q₁ q₂ : ℕ → RadialParameter → ℝ) n₀ (Cstock Cedit : ℝ) (hY : 0 ≤ Cedit)
        (hI : ∀ n : ℕ, n₀ ≤ n → 1 ≤ (n : ℝ) → ∀ p ∈ K ∪ S,
          |q₁ n p - p₁ p| ≤ Cstock / n ∧ |q₂ n p - p₂ p| ≤ Cstock / n)
        (hM : ∀ n : ℕ, n₀ ≤ n → 1 ≤ (n : ℝ) → ∀ p ∈ S,
          |F n p - E p| ≤ Cedit / n ∧
          |radialDerivative (F n) p - radialDerivative E p| ≤ Cedit / n ∧
          |radialDerivative (V n) p - radialDerivative U p| ≤ Cedit / n)
        (hF : ∀ n : ℕ, n₀ ≤ n → ∀ p ∈ K,
          ((fun X => F n (X, p.2)) =ᶠ[𝓝 p.1] (realizedE r E n · p.2)) ∧
          ((fun X => V n (X, p.2)) =ᶠ[𝓝 p.1] (realizedU r E U n · p.2))) ↦ show ∃ N, 0 < N ∧ ∀ n, N ≤ n → ∀ p ∈ K ∪ S,
          TrueConeLoop.InTrueCone (q₁ n p) (q₂ n p)
            (angularShear (F n) p) (signedAxialShear (F n) (V n) p) by
        obtain ⟨Cshear, _, hA4⟩ := realized_shears_uniform_bound r E U hK
          ha hm hp₂ hE hU haK hX hE0 haNom hbNom
        obtain ⟨ρK, hρK, hO⟩ := realized_loop_stable r hK ha hm hp₁ hp₂ haK hrelaxed
        obtain ⟨ρS, hρS, hP⟩ := nominal_stockShear_stable a m p₁ p₂ hS
          ha.continuous.continuousOn hm.continuous.continuousOn
          hp₁.continuous.continuousOn hp₂.continuous.continuousOn hScone
        obtain ⟨δ, D, hδ, _, hC1⟩ := compact_shear_perturbation E U hE hU hS hA7
        let C := max Cstock (max Cshear (D * Cedit))
        obtain ⟨Ncone, hZ, hA0⟩ := exists_integer_frequency C (min ρK ρS) (lt_min hρK hρS)
        obtain ⟨Nedit, _, hN⟩ := exists_integer_frequency Cedit δ hδ
        refine ⟨max n₀ (max Ncone Nedit), hZ.trans_le
          ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
        intro n hn p hp
        have hn₀ : n₀ ≤ n := (le_max_left _ _).trans hn
        have hA1 : Ncone ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hA2 : Nedit ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        obtain ⟨hn1, hA5⟩ := hA0 n hA1
        have hR : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
        have hH : ∀ c, c ≤ C → c / (n : ℝ) ≤ min ρK ρS := by
          intro c hc
          exact (div_le_div_of_nonneg_right hc hR.le).trans hA5
        obtain ⟨hq₁, hq₂⟩ := hI n hn₀ hn1 p hp
        have hB : Cstock / (n : ℝ) ≤ min ρK ρS := hH Cstock (le_max_left _ _)
        rcases hp with hpK | hpS
        · have heq := shears_eq_of_radial_eventuallyEq (p := p) (E := F n) (U := V n)
            (F := fun q => realizedE r E n q.1 q.2) (V := fun q => realizedU r E U n q.1 q.2)
            (hF n hn₀ p hpK).1 (hF n hn₀ p hpK).2
          obtain ⟨hA, hC⟩ := hA4 n hn1 p hpK
          have hs : Cshear / (n : ℝ) ≤ ρK :=
            (hH Cshear ((le_max_left _ _).trans (le_max_right _ _))).trans (min_le_left _ _)
          rw [heq.1, heq.2]
          exact hO p hpK (n * log p.1) _ _ _ _
            ((hq₁.trans hB).trans (min_le_left _ _))
            ((hq₂.trans hB).trans (min_le_left _ _)) (hA.trans hs) (hC.trans hs)
        · have hW := hC1 (F n) (V n) (Cedit / n) (div_nonneg hY hR.le)
            (hN n hA2).2 (hM n hn₀ hn1) p hpS
          have hs : D * (Cedit / (n : ℝ)) ≤ ρS := by
            rw [← mul_div_assoc]
            exact (hH (D * Cedit) ((le_max_right _ _).trans (le_max_right _ _))).trans
              (min_le_right _ _)
          apply hP p hpS _ _ _ _
            ((hq₁.trans hB).trans (min_le_right _ _))
            ((hq₂.trans hB).trans (min_le_right _ _))
          · rw [haS p hpS]
            exact hW.2.1.trans hs
          · rw [hbS p hpS]
            exact hW.2.2.trans hs) r E U hK ha hm hp₁ hp₂ hE hU haK
      (fun p hp => (hX p (Or.inl hp)).ne') (fun p hp => (hEp p (Or.inl hp)).ne')
      (fun p hp => haNom p (Or.inl hp)) (fun p hp => hbNom p (Or.inl hp)) hrelaxed S hS
      (fun p hp => hEp p (Or.inr hp)) (fun p hp => haNom p (Or.inr hp))
      (fun p hp => hbNom p (Or.inr hp)) hScone
      (fun n => (R n).E) (fun n => (R n).U)
      (fun n => ActivationStocks.profileStockOne (R n) h)
      (fun n => ActivationStocks.profileStockTwo (R n) h) M Cs (Ce * Cc) (mul_nonneg hCe.le hCc)
      hI hM hF
    refine ⟨max Nc Ns, hNc.trans_le (le_max_left _ _), ?_⟩
    intro n hn p hp
    have hns : (Ns : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    exact ⟨(hsb n hns p hp).1, hQ n ((le_max_left _ _).trans hn) p hp⟩
  obtain ⟨Nc, hNc, hQ⟩ := profiles_trueCone W r f E U hK hKW ha hm hp₁ hp₂ hf hE hU haK
    S hS hSW haNom hbNom hrelaxed hScone P Q hPf hPU hQf hQU hP0 J hJ hTJ hTD hTD'
    h hL hpos hstock₁ hstock₂ hBK hends hphys patch hgap A hA c hc N₀ Cc hCc.le hD
  obtain ⟨Nr, hNr⟩ := exists_nat_gt N₀
  let N : ℕ := max Nc Nr
  have hcn : Nc ≤ N := le_max_left _ _
  have hrn : N₀ ≤ (N : ℝ) := hNr.le.trans (by exact_mod_cast (le_max_right Nc Nr))
  refine ⟨N, c N, hc N, hNc.trans_le hcn, ?_, ?_, ?_⟩
  · grind [lt_of_not_ge]
  · intro η hη X hX
    have hA9 : FiveProfileMoments.physicalMoments patch b (A η) (G η) (c N η) =
        ModulatedHistories.repairDebt W r f E U N η := by
      simpa [c, dite_eq_left hrn] using (hA6 N hrn η (hJV N hrn hη)).1
    have hs := ModulatedHistories.actual_histories_restored W r f E U ha hm hp₂ hf hE hU
      patch hgap b A G (c N) N η X hX (hApos η).ne' (hpatchU η hη) (hpatchE η hη) hA9
    apply sub_eq_zero.1
    rw [ModulatedHistories.profileRows_sub (profileRepair (P N) patch A (c N) hA (hc N)) Q (hP0 N)]
    change ModulatedHistories.axisHistory
      (ModulatedHistories.applyRepairF patch A (c N) (P N).f)
      (ModulatedHistories.applyRepairU patch A (c N) (P N).U) (X, η) -
      ModulatedHistories.axisHistory Q.f Q.U (X, η) = 0
    rw [hPf N, hPU N, hQf, hQU, hs, sub_self]
  · intro p hp
    exact (fun {D D' : RadialDomain} (P : Profiles D) (Q : Profiles D')
      patch A c
      (hf : P.f = ModulatedHistories.applyRepairF patch A c Q.f)
      (hU : P.U = ModulatedHistories.applyRepairU patch A c Q.U)
      {p : Point} (hp : p.1 ∉ Ioo patch.left patch.right) ↦ show P.E p = Q.E p ∧ P.U p = Q.U p ∧
        angularShear P.E p = angularShear Q.E p ∧
        signedAxialShear P.E P.U p = signedAxialShear Q.E Q.U p by
        have hg := ModulatedHistories.repair_preserves_radial_germ patch A c Q.f Q.U p.1 p.2 hp
        have hEg : (fun X => P.E (X, p.2)) =ᶠ[𝓝 p.1] (fun X => Q.E (X, p.2)) := by
          filter_upwards [hg.1] with X hX
          change sqrt (2 * X) * P.f (X, p.2) = sqrt (2 * X) * Q.f (X, p.2)
          rw [hf, hX]
        have hUg : (fun X => P.U (X, p.2)) =ᶠ[𝓝 p.1] (fun X => Q.U (X, p.2)) := by
          simpa [hU] using hg.2
        exact ⟨hEg.eq_of_nhds, hUg.eq_of_nhds,
          shears_eq_of_radial_eventuallyEq (p := p) (E := P.E) (U := P.U) (F := Q.E) (V := Q.U) hEg hUg⟩) _ (P N) patch A (c N) rfl rfl hp

end Repaired

end NavierStokes.ModulatedCone
