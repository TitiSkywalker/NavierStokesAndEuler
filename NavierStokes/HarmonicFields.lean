module

public import NavierStokes.HarmonicCalculus
public import NavierStokes.MeanResidual
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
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
public import Init.Omega.Logic
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
open Complex

@[expose] public section

/-!
# Finite integer-harmonic fields

The coefficients form a genuine finite group algebra. Evaluation is the
literal exponential sum, multiplication is convolution, and angular means
are actual interval integrals over a period of length `2*pi`.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped BigOperators Topology ContDiff ComplexConjugate Pointwise

namespace NavierStokes.HarmonicFields
open scoped BigOperators Topology ContDiff ComplexConjugate Pointwise

abbrev Coefficients (α : Type*) := AddMonoidAlgebra (α → ℂ) ℤ

/-- Coefficient access for the wrapped group algebra. -/
instance {α : Type*} : CoeFun (Coefficients α) (fun _ => ℤ → α → ℂ) :=
  ⟨fun c => c.coeff⟩

abbrev Coefficients.support {α : Type*} (c : Coefficients α) : Finset ℤ := c.coeff.support

abbrev Coefficients.sum {α M : Type*} [AddCommMonoid M] (c : Coefficients α)
    (f : ℤ → (α → ℂ) → M) : M := c.coeff.sum f

noncomputable def character (j : ℤ) (φ : ℝ) : ℂ :=
  exp ((j : ℂ) * (φ : ℂ) * I)

@[simp] theorem character_zero φ : character 0 φ = 1 := by
  simp [character]

theorem character_add i j φ :
    character (i + j) φ = character i φ * character j φ := by simp [character, Int.cast_add, add_mul, exp_add]

theorem character_phase_add j φ ψ :
    character j (φ + ψ) = character j φ * character j ψ := by simp [character, ofReal_add, mul_add, add_mul, exp_add]

theorem character_int_mul (j kp : ℤ) θ :
    character j ((kp : ℝ) * θ) = character (j * kp) θ := by
  unfold character
  congr 1
  simp [ofReal_mul, ofReal_intCast, Int.cast_mul]
  ring

@[simp] theorem norm_character j φ : ‖character j φ‖ = 1 := by
  rw [character, (show (j : ℂ) * (φ : ℂ) * I = ((j * φ : ℝ) : ℂ) * I by simp [ofReal_mul, ofReal_intCast]), norm_exp_ofReal_mul_I]

theorem character_continuous j : Continuous (character j) := ((continuous_const.mul continuous_ofReal).mul continuous_const).cexp

noncomputable def characterHom (φ : ℝ) : Multiplicative ℤ →* ℂ where
  toFun j := character (Multiplicative.toAdd j) φ
  map_one' := character_zero φ
  map_mul' i j := character_add (Multiplicative.toAdd i) (Multiplicative.toAdd j) φ

noncomputable def evaluateHom {α : Type*} (x : α) (φ : ℝ) : Coefficients α →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Pi.evalRingHom (fun _ => ℂ) x) (characterHom φ)
    (fun _ _ => Commute.all _ _)

noncomputable def evaluate {α : Type*} (c : Coefficients α) (x : α) (φ : ℝ) : ℂ :=
  c.sum (fun j a => a x * character j φ)

theorem evaluate_eq_hom {α} c (x : α) φ :
    evaluate c x φ = evaluateHom x φ c := rfl

@[simp] theorem evaluate_zero {α} x φ :
    evaluate (0 : Coefficients α) x φ = 0 := (evaluateHom x φ).map_zero

theorem evaluate_add {α} c d (x : α) φ :
    evaluate (c + d) x φ = evaluate c x φ + evaluate d x φ := (evaluateHom x φ).map_add c d

/-- The actual product of two finite fields is evaluation of the finite
coefficient convolution. -/
theorem evaluate_mul {α} c d (x : α) φ :
    evaluate (c * d) x φ = evaluate c x φ * evaluate d x φ := (evaluateHom x φ).map_mul c d

theorem evaluate_single {α} j a x φ :
    evaluate (AddMonoidAlgebra.single j a : Coefficients α) x φ = a x * character j φ := by
  simp [evaluate, Coefficients.sum]

theorem evaluate_over {α} c s
    (hs : c.support ⊆ s) (x : α) φ :
    evaluate c x φ = ∑ j ∈ s, c j x * character j φ := by
  apply Finset.sum_subset hs
  intro j hj hA
  rw [Finsupp.notMem_support_iff.1 hA]
  simp

/-- The slow/auxiliary parameter is `x`. Its coefficient functions have
no angular input. The angular frequency is the literal integer `j*kp`. -/
noncomputable def field {α : Type*} (c : Coefficients α) (k : ℝ) (Φ : α → ℝ)
    (kp : ℤ) (p : α × ℝ) : ℂ := evaluate c p.1 (k * Φ p.1 + (kp : ℝ) * p.2)

theorem field_expansion {α} c k Φ
    kp (x : α) θ :
    field c k Φ kp (x, θ) =
      ∑ j ∈ c.support, c j x * character j (k * Φ x) * character (j * kp) θ := by simp [field, evaluate, Finsupp.sum, character_phase_add, character_int_mul, mul_assoc]

theorem field_mul {α} c d k Φ
    kp (p : α × ℝ) :
    field (c * d) k Φ kp p = field c k Φ kp p * field d k Φ kp p :=
  evaluate_mul c d p.1 _

theorem field_angular_continuous {α} c k
    Φ kp (x : α) : Continuous (fun θ => field c k Φ kp (x, θ)) := by simp [field_expansion, continuous_finsetSum, continuous_const.fun_mul, character_continuous]

noncomputable def period : ℝ := 2 * Real.pi

theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

theorem period_ne_zero : period ≠ 0 := period_pos.ne'

/-- This is a genuine normalized angular integral. -/
noncomputable def angularMean (f : ℝ → ℂ) : ℂ :=
  (period : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..period, f θ

theorem character_period j : character j period = 1 := by
  rw [character, (show (j : ℂ) * (period : ℂ) * I =
      (j : ℂ) * (2 * Real.pi * I) by
      simp [period, ofReal_mul, ofReal_ofNat]
      ring), exp_int_mul_two_pi_mul_I]

theorem field_angular_periodic {α} c k
    Φ kp (x : α) :
    Periodic (fun θ => field c k Φ kp (x, θ)) period := by
  intro θ
  simp [field_expansion]
  exact Finset.sum_congr rfl (fun j _ => congrArg
    (c j x * character j (k * Φ x) * ·) ((fun j ↦ show Periodic (character j) period by
        intro θ
        rw [character_phase_add, character_period, mul_one]) (j * kp) θ))

theorem angularMean_sum {ι} s (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    angularMean (∑ i ∈ s, f i ·) = ∑ i ∈ s, angularMean (f i) := by
  simp [angularMean]
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).intervalIntegrable _ _),
    Finset.mul_sum]

/-- Nonzero integer angular frequency makes the actual angular mean pick
precisely the zero harmonic, regardless of the slow phase or carrier band. -/
theorem angularMean_field {α} c k Φ
    {kp} (hkp : kp ≠ 0) (x : α) :
    angularMean (fun θ => field c k Φ kp (x, θ)) = c 0 x := by
  simp only [field_expansion]
  rw [angularMean_sum c.support _ (fun j _ => continuous_const.fun_mul (character_continuous _))]
  simp only [(fun A j ↦ show angularMean (A * character j ·) = if j = 0 then A else 0 by
      rw [angularMean, intervalIntegral.integral_const_mul, (fun j ↦ show (∫ θ in (0 : ℝ)..period, character j θ) = if j = 0 then (period : ℂ) else 0 by
          by_cases hj : j = 0
          · simp [hj]
          · rw [ite_eq_right hj]
            rw [(show character j = fun θ : ℝ => exp (((j : ℂ) * I) * θ) by
                funext θ
                unfold character
                congr 1
                ring), integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.2 hj) I_ne_zero : (j : ℂ) * I ≠ 0)]
            simp [(show exp (((j : ℂ) * I) * (period : ℂ)) = 1 by
                convert! character_period j using 1
                unfold character
                congr 1
                ring)])]
      by_cases hj : j = 0
      · rw [ite_eq_left hj, ite_eq_left hj]
        have hp : (period : ℂ) ≠ 0 := ofReal_ne_zero.2 period_ne_zero
        field_simp
      · simp [hj]), mul_eq_zero, hkp, or_false]
  by_cases h0 : 0 ∈ c.support
  · simp [h0]
  · have hc : c 0 = 0 := Finsupp.notMem_support_iff.1 h0
    simp [h0, hc]

theorem convolution_apply {α} (c d : Coefficients α) m x :
    (c * d) m x = ∑ j ∈ c.support, c j x * d (m - j) x := by
  rw [AddMonoidAlgebra.coeff_mul]
  simp [Finsupp.sum, Finset.sum_apply, ite_apply, Pi.mul_apply, Pi.zero_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [show ∀ l, j + l = m ↔ l = m - j by intro l; omega]
  rw [Finset.sum_ite_eq']
  by_cases hm : m - j ∈ d.support
  · simp [hm]
  · have hd : d (m - j) = 0 := Finsupp.notMem_support_iff.1 hm
    simp [hm, hd]

theorem angularMean_product {α} c d k Φ
    {kp} (hkp : kp ≠ 0) (x : α) :
    angularMean (fun θ => field c k Φ kp (x, θ) * field d k Φ kp (x, θ)) =
      ∑ j ∈ c.support, c j x * d (-j) x := by
  rw [(show (fun θ => field c k Φ kp (x, θ) * field d k Φ kp (x, θ)) =
      (fun θ => field (c * d) k Φ kp (x, θ)) by
      funext θ
      exact (field_mul c d k Φ kp (x, θ)).symm), angularMean_field (c * d) k Φ hkp x, convolution_apply]
  simp [zero_sub]

noncomputable def conjugateReverse {α : Type*} (c : Coefficients α) : Coefficients α :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.equivMapDomain (Equiv.neg ℤ)
    (Finsupp.mapRange (fun a => fun x => conj (a x)) (by ext x; simp) c.coeff)

@[simp] theorem conjugateReverse_apply {α} c j (x : α) :
    conjugateReverse c j x = conj (c (-j) x) := rfl

theorem evaluate_conjugateReverse {α} c (x : α) φ :
    evaluate (conjugateReverse c) x φ = conj (evaluate c x φ) := by
  unfold evaluate conjugateReverse Coefficients.sum
  simp only []
  rw [Finsupp.sum_equivMapDomain, Finsupp.sum_mapRange_index (fun _ => by simp)]
  simp only [Equiv.neg_apply, Finsupp.sum, map_sum, map_mul, (fun j φ ↦ show character (-j) φ = conj (character j φ) by
      rw [character, character, ← exp_conj]
      congr 1
      simp only [Int.cast_neg, map_mul, map_intCast, conj_ofReal, conj_I]
      ring)]

def ConjugateSymmetric {α : Type*} (c : Coefficients α) : Prop :=
  ∀ j x, c (-j) x = conj (c j x)

theorem conjugateReverse_eq_self {α} {c : Coefficients α}
    (hc : ConjugateSymmetric c) : conjugateReverse c = c := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  funext x
  rw [conjugateReverse_apply, hc j x]
  simp

theorem evaluate_conj_eq_self {α} {c}
    (hc : ConjugateSymmetric c) (x : α) φ : conj (evaluate c x φ) = evaluate c x φ := by
  rw [← evaluate_conjugateReverse, conjugateReverse_eq_self hc]

theorem field_real {α} {c} (hc : ConjugateSymmetric c)
    k Φ kp (p : α × ℝ) :
    ((field c k Φ kp p).re : ℂ) = field c k Φ kp p := conj_eq_iff_re.1 (evaluate_conj_eq_self hc p.1 _)

def BandLimited {α : Type*} (c : Coefficients α) (N : ℕ) : Prop :=
  ∀ j ∈ c.support, j.natAbs ≤ N

theorem BandLimited.mono {α} {c : Coefficients α} {M N}
    (hc : BandLimited c M) (hMN : M ≤ N) : BandLimited c N :=
  fun j hj => (hc j hj).trans hMN

theorem BandLimited.add {α} {c d : Coefficients α} {N}
    (hc : BandLimited c N) (hd : BandLimited d N) : BandLimited (c + d) N := by
  intro j hj
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with hj | hj
  · exact hc j hj
  · exact hd j hj

theorem BandLimited.mul {α} {c d : Coefficients α} {M N}
    (hc : BandLimited c M) (hd : BandLimited d N) : BandLimited (c * d) (M + N) := by
  intro j hj
  obtain ⟨i, hi, l, hl, rfl⟩ := Finset.mem_add.1 ((AddMonoidAlgebra.support_coeff_mul_subset c d : (c * d).support ⊆ c.support + d.support) hj)
  exact (Int.natAbs_add_le i l).trans (Nat.add_le_add (hc i hi) (hd l hl))

theorem band_single_zero {α} a :
    BandLimited (AddMonoidAlgebra.single (0 : ℤ) a : Coefficients α) 0 := by
  intro j hj
  simp [(Finset.mem_singleton.1 (Finsupp.support_single_subset hj) : j = 0)]

noncomputable def constantCoefficient {α : Type*} (a : α → ℂ) : Coefficients α :=
  AddMonoidAlgebra.single 0 a

theorem band_constantCoefficient {α} (a : α → ℂ) :
    BandLimited (constantCoefficient a) 0 := band_single_zero a

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem character_eq_carrier j k Φ (x : E) :
    character j (k * Φ x) = HarmonicCalculus.carrier (k * (j : ℝ)) Φ x := by
  apply congrArg exp
  simp [HarmonicCalculus.phaseFactor, ofReal_mul, ofReal_intCast]
  ring

noncomputable def derivativeCoefficient (V : E → E) (k : ℝ) (Φ : E → ℝ)
    (j : ℤ) (a : E → ℂ) (x : E) : ℂ :=
  HarmonicCalculus.along V a x + HarmonicCalculus.phaseFactor (k * (j : ℝ)) *
    ofReal (HarmonicCalculus.along V Φ x) * a x

theorem derivativeCoefficient_zero V k Φ j :
    derivativeCoefficient V k Φ j (0 : E → ℂ) = 0 := by
  funext x
  simp [derivativeCoefficient, HarmonicCalculus.along]

noncomputable def differentiate (V : E → E) (k : ℝ) (Φ : E → ℝ)
    (c : Coefficients E) : Coefficients E :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset c.support (fun j => derivativeCoefficient V k Φ j (c j)) (by
    intro j hj
    by_contra hnot
    apply hj
    change derivativeCoefficient V k Φ j (c j) = 0
    rw [Finsupp.notMem_support_iff.1 hnot, derivativeCoefficient_zero])

@[simp] theorem differentiate_apply V k Φ
    (c : Coefficients E) j :
    differentiate V k Φ c j = derivativeCoefficient V k Φ j (c j) := rfl

theorem support_differentiate V k Φ (c : Coefficients E) :
    (differentiate V k Φ c).support ⊆ c.support := by
  unfold Coefficients.support differentiate
  simp only []
  exact Finsupp.support_onFinset_subset

theorem BandLimited.differentiate V k Φ
    {c : Coefficients E} {N} (hc : BandLimited c N) :
    BandLimited (differentiate V k Φ c) N :=
  fun j hj => hc j (support_differentiate V k Φ c hj)

theorem along_field_slow V k Φ kp
    c θ {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) (hc : ∀ j ∈ c.support, DifferentiableAt ℝ (c j) x) :
    HarmonicCalculus.along V (fun y => field c k Φ kp (y, θ)) x =
      field (differentiate V k Φ c) k Φ kp (x, θ) := by
  rw [(show (fun y => field c k Φ kp (y, θ)) = fun y => ∑ j ∈ c.support,
      (c j y * HarmonicCalculus.carrier (k * (j : ℝ)) Φ y) * character (j * kp) θ by
      funext y
      simp [field_expansion, character_eq_carrier])]
  change fderiv ℝ (fun y => ∑ j ∈ c.support,
    (c j y * HarmonicCalculus.carrier (k * (j : ℝ)) Φ y) * character (j * kp) θ) x (V x) = _
  rw [fderiv_fun_sum (fun j hj => ((hc j hj).fun_mul
    (HarmonicCalculus.differentiableAt_carrier (k * (j : ℝ)) hΦ)).mul_const _)]
  simp [_root_.sum_apply]
  rw [field, evaluate_over _ c.support (support_differentiate V k Φ c)]
  simp [differentiate_apply, character_phase_add, character_int_mul, character_eq_carrier]
  apply Finset.sum_congr rfl
  intro j hj
  have hm : DifferentiableAt ℝ (HarmonicCalculus.mode (k * (j : ℝ)) Φ (c j)) x :=
    (hc j hj).fun_mul (HarmonicCalculus.differentiableAt_carrier (k * (j : ℝ)) hΦ)
  change HarmonicCalculus.along V
    (HarmonicCalculus.mode (k * (j : ℝ)) Φ (c j) · * character (j * kp) θ) x = _
  rw [HarmonicCalculus.along_mul V hm (differentiableAt_const _),
    HarmonicCalculus.along_mode V (k * (j : ℝ)) hΦ (hc j hj)]
  simp [HarmonicCalculus.along, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply,
    mul_zero, add_zero, derivativeCoefficient]
  ring

theorem derivativeCoefficient_contDiffOn {U} (hU : IsOpen U)
    {V} {Φ} {a : E → ℂ}
    (hV : ContDiffOn ℝ ∞ V U) (hΦ : ContDiffOn ℝ ∞ Φ U) (ha : ContDiffOn ℝ ∞ a U)
    k j : ContDiffOn ℝ ∞ (derivativeCoefficient V k Φ j a) U :=
  (HarmonicCalculus.contDiffOn_along hU hV ha).add
    ((contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
      (HarmonicCalculus.contDiffOn_along hU hV hΦ))).mul ha)

end Derivatives

noncomputable def angularDifferentiate {α : Type*} (kp : ℤ) (c : Coefficients α) :
    Coefficients α :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset c.support (fun j x => (((j * kp : ℤ) : ℂ) * I) * c j x) (by
    intro j hj
    by_contra hn
    apply hj
    funext x
    simp [(Finsupp.notMem_support_iff.1 hn : c j = 0)])

@[simp] theorem angularDifferentiate_apply {α} kp c
    j (x : α) :
    angularDifferentiate kp c j x = (((j * kp : ℤ) : ℂ) * I) * c j x := rfl

theorem support_angularDifferentiate {α} kp (c : Coefficients α) :
    (angularDifferentiate kp c).support ⊆ c.support := by
  unfold Coefficients.support angularDifferentiate
  simp only []
  exact Finsupp.support_onFinset_subset

theorem BandLimited.angularDifferentiate {α} kp {c : Coefficients α}
    {N} (hc : BandLimited c N) : BandLimited (angularDifferentiate kp c) N :=
  fun j hj => hc j (support_angularDifferentiate kp c hj)

/-- The literal angular derivative acts diagonally on the same harmonic
values, with multiplier `i*j*kp`. -/
theorem field_hasDerivAt_angle {α} c k
    Φ kp (x : α) θ :
    HasDerivAt (fun a => field c k Φ kp (x, a))
      (field (angularDifferentiate kp c) k Φ kp (x, θ)) θ := by
  convert! (HasDerivAt.fun_sum (u := c.support) (fun j _ =>
      ((fun j θ ↦ show HasDerivAt (character j) (((j : ℂ) * I) * character j θ) θ by
          let c : ℂ := (j : ℂ) * I
          have hd := (show HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ by simpa [mul_one, id_eq] using (((hasDerivAt_id (θ : ℂ)).const_mul c).comp_ofReal)).cexp
          simp [(show ∀ x : ℝ, exp (c * (x : ℂ)) = character j x by
              intro x
              apply congrArg exp
              dsimp [c]
              ring)] at hd
          convert! hd using 1
          dsimp [c]
          ring) (j * kp) θ).const_mul (c j x * character j (k * Φ x)))) using 1
  · funext a
    exact field_expansion c k Φ kp x a
  · rw [field, evaluate_over _ c.support (support_angularDifferentiate kp c)]
    apply Finset.sum_congr rfl
    intro j hj
    simp [angularDifferentiate_apply, character_phase_add, character_int_mul]
    ring

end NavierStokes.HarmonicFields
