module

public import NavierStokes.LinearWaveBounds
public import NavierStokes.CorrectionState
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Mathlib.Algebra.Polynomial.Laurent
public import NavierStokes.AxisymmetricResidual
public import NavierStokes.HarmonicFields
open Finset

@[expose] public section

/-!
# Explicit harmonic witnesses for the retained error fields

Every representation in this file is constructed from its source field.
Gaussian errors retain the original carrier and its conjugate, while actual
mean aliases occupy the zero mode. No full-residual identity is assumed.
-/

noncomputable section

namespace NavierStokes.ErrorHarmonics

open Set Filter Function MeasureTheory
open HarmonicFields CorrectionState
open scoped BigOperators ContDiff Topology ComplexConjugate

noncomputable def conjugatePair {D : Type} (j : ℤ) (a : D → ℂ) : Coefficients D := by
  let c : Coefficients D := AddMonoidAlgebra.single j (a · / 2)
  exact c + conjugateReverse c

theorem evaluate_conjugatePair {D} j a (x : D) φ :
    evaluate (conjugatePair j a) x φ = ((a x * character j φ).re : ℂ) := by
  rw [conjugatePair, evaluate_add, evaluate_conjugateReverse, evaluate_single,
    Complex.re_eq_add_conj]
  simp [map_mul, map_div₀, map_ofNat]
  ring

theorem field_conjugatePair {D} j a k Φ
    kp (p : D × ℝ) :
    field (conjugatePair j a) k Φ kp p =
      ((a p.1 * character j (k * Φ p.1 + (kp : ℝ) * p.2)).re : ℂ) :=
  evaluate_conjugatePair j a p.1 _

theorem conjugatePair_symmetric {D} j (a : D → ℂ) :
    ConjugateSymmetric (conjugatePair j a) := by
  intro m x
  let c : Coefficients D := AddMonoidAlgebra.single j (a · / 2)
  change c (-m) x + conj (c (-(-m)) x) = conj (c m x + conj (c (-m) x))
  simp [map_add, neg_neg, starRingEnd_self_apply]
  exact add_comm _ _

theorem band_single {D : Type} j a :
    BandLimited (AddMonoidAlgebra.single j a : Coefficients D) j.natAbs := by
  intro m hm
  exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hm)) ▸ le_rfl

theorem band_conjugateReverse {D : Type} {c : Coefficients D} {N}
    (hc : BandLimited c N) : BandLimited (conjugateReverse c) N := by
  intro j hj
  simpa [Int.natAbs_neg] using hc (-j) (show -j ∈ c.support by
      by_contra hn
      exact (Finsupp.mem_support_iff.1 hj) (show conjugateReverse c j = 0 by
          funext x
          simp [conjugateReverse_apply, (Finsupp.notMem_support_iff.1 hn), Pi.zero_apply, map_zero]))

theorem band_conjugatePair {D} j (a : D → ℂ) :
    BandLimited (conjugatePair j a) j.natAbs :=
  (band_single j (a · / 2)).add
    (band_conjugateReverse (band_single j (a · / 2)))

noncomputable def pairedBlock {D : Type} (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (a : ℕ → D → HarmonicCalculus.ComplexVector) : HarmonicBlock D where
  velocity n i := conjugatePair j (a n · i)
  pressure _ := 0
  frequency := k
  phase := Φ
  angularFrequency := kp

theorem pairedBlock_band {D} j k Φ
    kp (a : ℕ → D → HarmonicCalculus.ComplexVector) :
    HarmonicBlock.BandLimited (pairedBlock j k Φ kp a) j.natAbs := by
  refine ⟨fun n i => band_conjugatePair j (a n · i), ?_⟩
  intro n l hl
  simp [pairedBlock] at hl

theorem pairedBlock_evaluation {D} j k Φ
    kp a n (p : D × ℝ) i :
    (pairedBlock j k Φ kp a).oscillation n p i =
      (a n p.1 i * character j (k n * Φ n p.1 + (kp n : ℝ) * p.2)).re := by
  have h := congrArg Complex.re (field_conjugatePair j (a n · i) (k n) (Φ n) (kp n) p)
  simp only [Complex.ofReal_re] at h
  exact h

noncomputable def zeroBlock {D : Type} (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (a : MeanVector D) : HarmonicBlock D where
  velocity n i := constantCoefficient (fun x => (a n x i : ℂ))
  pressure _ := 0
  frequency := k
  phase := Φ
  angularFrequency := kp

theorem zeroBlock_symmetric {D} k Φ kp
    (a : MeanVector D) n i :
    ConjugateSymmetric ((zeroBlock k Φ kp a).velocity n i) := by
  intro j x
  by_cases hj : j = 0 <;> simp [zeroBlock, constantCoefficient, hj]

section GaussianErrors

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Independence of the explicit angular coordinate. -/
def AngleIndependent (f : ℕ → D × ℝ → E) : Prop :=
  ∀ n x θ, f n (x, θ) = f n (x, 0)

theorem dfast_angleIndependent (d : LinearWaveBounds.GraphDirections (D × ℝ))
    {ψ : ℕ → D × ℝ → ℝ} (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψa : AngleIndependent ψ) :
    AngleIndependent (d.Dfast ψ) := by
  intro n x θ
  let q : D → ℝ := fun y => ψ n (y, 0)
  let L : D × ℝ →L[ℝ] D := ContinuousLinearMap.fst ℝ D ℝ
  have hq : ContDiff ℝ ∞ q := (hψ n).comp (contDiff_id.prodMk contDiff_const)
  have hd (t : ℝ) := (((hq.differentiable (by simp)) x).hasFDerivAt).comp (x, t) L.hasFDerivAt
  simp [LinearWaveBounds.GraphDirections.Dfast, LinearWaveBounds.GraphDirections.fastField,
    HarmonicCalculus.along, (funext (fun p => hψa n p.1 p.2) : ψ n = q ∘ L), (hd θ).fderiv, (hd 0).fderiv]

theorem excludedSlotError_angleIndependent d
    {ψ} {a source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector}
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψa : AngleIndependent ψ)
    (ha : AngleIndependent a) (hs : AngleIndependent source) :
    AngleIndependent (LinearWaveBounds.excludedSlotError d ψ a source) := by
  intro n x θ
  simp [LinearWaveBounds.excludedSlotError, dfast_angleIndependent d hψ hψa n x θ,
    hψa n x θ, ha n x θ, hs n x θ]

/-- The retained Gaussian term as a literal real carrier field. -/
noncomputable def gaussianField (d : LinearWaveBounds.GraphDirections (D × ℝ))
    (ψ : ℕ → D × ℝ → ℝ) (a source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector)
    (j : ℤ) (k : ℕ → ℝ) (Ψ : ℕ → D × ℝ → ℝ) : Oscillation D :=
  fun n p i => (HarmonicCalculus.vectorMode (k n * (j : ℝ)) (Ψ n)
    (LinearWaveBounds.excludedSlotError d ψ a source n) p i).re

noncomputable def gaussianBlock (d : LinearWaveBounds.GraphDirections (D × ℝ))
    (ψ : ℕ → D × ℝ → ℝ) (a source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector)
    (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : HarmonicBlock D :=
  pairedBlock j k Φ kp (fun n x => LinearWaveBounds.excludedSlotError d ψ a source n (x, 0))

theorem gaussianBlock_band d
    ψ a source
    j k (Φ : ℕ → D → ℝ) kp :
    HarmonicBlock.BandLimited (gaussianBlock d ψ a source j k Φ kp) j.natAbs :=
  pairedBlock_band j k Φ kp _

/-- The witness evaluates to the actual error, from primitive angular
independence and the actual phase identity. No error representation is assumed. -/
theorem gaussianBlock_represents d
    {ψ} {a source}
    j k Φ (Ψ : ℕ → D × ℝ → ℝ) kp
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψa : AngleIndependent ψ)
    (ha : AngleIndependent a) (hs : AngleIndependent source)
    (hphase : ∀ n x θ, k n * Ψ n (x, θ) = k n * Φ n x + (kp n : ℝ) * θ) :
    (gaussianBlock d ψ a source j k Φ kp).oscillation = gaussianField d ψ a source j k Ψ := by
  funext n p i
  change (pairedBlock j k Φ kp _).oscillation n p i = _
  rw [pairedBlock_evaluation]
  change (LinearWaveBounds.excludedSlotError d ψ a source n (p.1, 0) i *
    character j (k n * Φ n p.1 + (kp n : ℝ) * p.2)).re =
      (LinearWaveBounds.excludedSlotError d ψ a source n p i * HarmonicCalculus.carrier
        (k n * (j : ℝ)) (Ψ n) p).re
  rw [← character_eq_carrier j (k n) (Ψ n) p, hphase n p.1 p.2, excludedSlotError_angleIndependent d hψ hψa ha hs n p.1 p.2]

end GaussianErrors

section AliasErrors

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

end AliasErrors

/-- Conjugacy is kept for both velocity and pressure coefficients. -/
def RealBlock {D : Type} (b : HarmonicBlock D) : Prop :=
  (∀ n i, ConjugateSymmetric (b.velocity n i)) ∧ ∀ n, ConjugateSymmetric (b.pressure n)

theorem band_sum {D ι : Type} s (a : ι → Coefficients D) N
    (ha : ∀ l ∈ s, BandLimited (a l) N) :
    BandLimited (∑ l ∈ s, a l) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BandLimited]
  | @insert l s hl ih =>
    rw [sum_insert hl]
    exact (ha l (mem_insert_self _ _)).add
      (ih (fun m hm => ha m (Finset.mem_insert_of_mem hm)))

theorem symmetric_sum {D ι : Type} s (a : ι → Coefficients D)
    (ha : ∀ l ∈ s, ConjugateSymmetric (a l)) :
    ConjugateSymmetric (∑ l ∈ s, a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j x; simp
  | @insert l s hl ih =>
    rw [sum_insert hl]
    exact (fun {D : Type} {a b : Coefficients D}
        (ha : ConjugateSymmetric a) (hb : ConjugateSymmetric b) ↦ show ConjugateSymmetric (a + b) by
        intro j x
        change a (-j) x + b (-j) x = conj (a j x + b j x)
        rw [map_add, ha j x, hb j x]) (ha l (mem_insert_self _ _))
      (ih (fun m hm => ha m (Finset.mem_insert_of_mem hm)))

/-- Accumulation is coefficient addition within one fixed label. Distinct
labels are left distinct even if their numerical carriers coincide. -/
noncomputable def sumBlock {D ι : Type} (s : Finset ι)
    (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) (b : ι → HarmonicBlock D) :
    HarmonicBlock D where
  velocity n i := ∑ l ∈ s, (b l).velocity n i
  pressure n := ∑ l ∈ s, (b l).pressure n
  frequency := k
  phase := Φ
  angularFrequency := kp

theorem sumBlock_band {D ι} s
    k Φ kp (b : ι → HarmonicBlock D)
    N (hb : ∀ l ∈ s, HarmonicBlock.BandLimited (b l) N) :
    HarmonicBlock.BandLimited (sumBlock s k Φ kp b) N :=
  ⟨fun n i => band_sum s _ N (fun l hl => (hb l hl).1 n i),
    fun n => band_sum s _ N (fun l hl => (hb l hl).2 n)⟩

theorem sumBlock_real {D ι} s
    k Φ kp (b : ι → HarmonicBlock D)
    (hb : ∀ l ∈ s, RealBlock (b l)) : RealBlock (sumBlock s k Φ kp b) :=
  ⟨fun n i => symmetric_sum s _ (fun l hl => (hb l hl).1 n i),
    fun n => symmetric_sum s _ (fun l hl => (hb l hl).2 n)⟩

theorem sumBlock_represents {D ι} s
    k Φ kp (b : ι → HarmonicBlock D)
    (hk : ∀ l ∈ s, (b l).frequency = k) (hΦ : ∀ l ∈ s, (b l).phase = Φ)
    (hkp : ∀ l ∈ s, (b l).angularFrequency = kp) :
    (sumBlock s k Φ kp b).oscillation = ∑ l ∈ s, (b l).oscillation := by
  funext n p i
  simp [HarmonicBlock.oscillation, sumBlock, field, evaluate_eq_hom, map_sum,
    Finset.sum_apply, Complex.re_sum]
  apply sum_congr rfl
  intro l hl
  rw [hk l hl, hΦ l hl, hkp l hl]

section FiniteStages

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Only primitive data are stored. The error field and its coefficients are
computed from the cutoff derivative, amplitudes, and carrier. -/
structure GaussianData (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  directions : LinearWaveBounds.GraphDirections (D × ℝ)
  cutoff : ℕ → D × ℝ → ℝ
  amplitude : ℕ → D × ℝ → HarmonicCalculus.ComplexVector
  source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector
  harmonic : ℤ
  phase : ℕ → D × ℝ → ℝ

noncomputable def GaussianData.error (g : GaussianData D) (k : ℕ → ℝ) : Oscillation D :=
  gaussianField g.directions g.cutoff g.amplitude g.source g.harmonic k g.phase

end FiniteStages

section AliasStages

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

end AliasStages

section AxisymmetricBase

open ProblemStatement AxisymmetricFields

end AxisymmetricBase

end NavierStokes.ErrorHarmonics
