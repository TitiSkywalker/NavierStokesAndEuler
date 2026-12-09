module

public import Euler.H6Pressure
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Internal.Linear
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
open Finset

@[expose] public section

/-! Positive external-order commutators in actual fixed-order Sobolev blocks. -/

noncomputable section

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

/-- The zero field has a genuine strong Sobolev jet at every finite order. -/
def zeroJet : (q : ℕ) → SpatialJet period directions q (0 : LiftL2 period)
  | 0 => .zero 0
  | q + 1 => .succ (fun _ => 0) (fun _ => zeroJet q) (fun _ => by
      simpa [map_zero] using hasDerivAt_const (0 : ℝ) (0 : LiftL2 period))

@[simp]
theorem sobolevSize_zero q : sobolevSize period (directions := directions) q 0 = 0 := by
  rw [sobolevSize_eq period (zeroJet period q), (fun q ↦ show (zeroJet period (directions := directions) q).sobolevNorm = 0 by
      induction q with
      | zero => simp [zeroJet, SpatialJet.sobolevNorm]
      | succ q ih => simp [zeroJet, SpatialJet.sobolevNorm, ih])]

variable {period}

/-- An actual base-order Sobolev jet for the external product commutator. -/
def commutatorJet {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : CoefficientJet period directions s A)
    (J : SpatialJet period directions s f)
    (w : Fin n → Fin 4) (h : n + q ≤ s) :
    SpatialJet period directions q
      ((SpatialJet.multiply K J).word w - A.operator (J.word w)) :=
  (SpatialJet.derivativeJet (SpatialJet.multiply K J) w h).sub
    (SpatialJet.multiply (CoefficientJet.restrict K q (by omega))
      (SpatialJet.derivativeJet J w h))

/-- Sum of the actual base Sobolev norms of the external product commutators. -/
def commutatorBlock {s : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : CoefficientJet period directions s A)
    (J : SpatialJet period directions s f) (q n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin 4, sobolevSize period (directions := directions) q
    ((SpatialJet.multiply K J).word w - A.operator (J.word w))

theorem commutatorBlock_zero {s q} {A} {f}
    (K : CoefficientJet period directions s A)
    (J : SpatialJet period directions s f) : commutatorBlock K J q 0 = 0 := by
  simp [commutatorBlock]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The external commutator recurrence uses a fixed Sobolev norm at every leaf. -/
theorem commutatorBlock_succ_le {s q n} {A} {f}
    (K : CoefficientJet period directions (s + 1) A)
    (J : SpatialJet period directions (s + 1) f) (h : n + q ≤ s) :
    commutatorBlock K J q (n + 1) ≤
      match K, J with
      | .succ _ lowerA _, .succ _ lowerF _ =>
          ∑ i, (commutatorBlock K.truncate (lowerF i) q n +
            blockNorm period (SpatialJet.multiply (lowerA i) J.truncate) q n) := by
  cases K with
  | succ dA lowerA hA =>
    cases J with
    | succ df lowerF hF =>
      let K := CoefficientJet.succ dA lowerA hA
      let J := SpatialJet.succ df lowerF hF
      rw [commutatorBlock, sum_word_snoc]
      apply sum_le_sum
      intro i _
      rw [commutatorBlock, blockNorm_eq_word_sizes _ h, ← sum_add_distrib]
      apply sum_le_sum
      intro w _
      rw [multiply_word_snoc]
      simp [SpatialJet.word_succ, Fin.init_snoc]
      rw [(show (Fin.snoc (α := fun _ => Fin 4) w i) (Fin.last n) = i by simp [Fin.snoc])]
      rw [show (SpatialJet.multiply K.truncate (lowerF i)).word w + (SpatialJet.multiply (lowerA i) J.truncate).word w - A.operator ((lowerF i).word w) = ((SpatialJet.multiply K.truncate (lowerF i)).word w - A.operator ((lowerF i).word w)) + (SpatialJet.multiply (lowerA i) J.truncate).word w by abel]
      exact sobolevSize_add_le
        (commutatorJet K.truncate (lowerF i) w h)
        (SpatialJet.derivativeJet (SpatialJet.multiply (lowerA i) J.truncate) w h)

/-- The complete external commutator estimate has only positive coefficient derivative orders. -/
theorem commutatorBlock_bound {s q n} {A} {f}
    (K : CoefficientJet period directions s A)
    (J : SpatialJet period directions s f) (h : n + q ≤ s) :
    commutatorBlock K J q n ≤
      commutatorConvolution (coefficientBlock period K q) (blockNorm period J q) n := by
  induction n generalizing s A f with
  | zero => simp [commutatorConvolution_eq_sum, commutatorBlock_zero]
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases K with
      | succ dA lowerA hA =>
        cases J with
        | succ df lowerF hF =>
          let K := CoefficientJet.succ dA lowerA hA
          let J := SpatialJet.succ df lowerF hF
          calc
            _ ≤ ∑ i, (commutatorBlock K.truncate (lowerF i) q n +
                blockNorm period (SpatialJet.multiply (lowerA i) J.truncate) q n) :=
              commutatorBlock_succ_le K J (by omega)
            _ ≤ ∑ i, (commutatorConvolution (coefficientBlock period K q)
                  (blockNorm period (lowerF i) q) n +
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n) :=
              sum_le_sum (fun i _ => (show ∀ i,
              commutatorBlock K.truncate (lowerF i) q n +
                blockNorm period (SpatialJet.multiply (lowerA i) J.truncate) q n ≤
              commutatorConvolution (coefficientBlock period K q) (blockNorm period (lowerF i) q) n +
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n by
                  intro i
                  have hC := ih K.truncate (lowerF i) (by omega : n + q ≤ s)
                  have hB := multiply_blockNorm_bound (lowerA i) J.truncate (by omega : n + q ≤ s)
                  have hD : commutatorConvolution (coefficientBlock period K.truncate q)
                      (blockNorm period (lowerF i) q) n =
                      commutatorConvolution (coefficientBlock period K q) (blockNorm period (lowerF i) q) n :=
                    commutatorConvolution_congr _ _ _ _ n
                      (fun l hl => coefficientBlock_truncate K (by omega)) (fun _ _ => rfl)
                  have hE : leibnizConvolution (coefficientBlock period (lowerA i) q)
                      (blockNorm period J.truncate q) n =
                      leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n :=
                    leibnizConvolution_congr _ _ _ _ n
                      (fun _ _ => rfl) (fun l hl => blockNorm_truncate J (by omega))
                  rw [hD] at hC
                  rw [hE] at hB
                  exact add_le_add hC hB) i)
            _ = commutatorConvolution (coefficientBlock period K q)
                  (∑ i, blockNorm period (lowerF i) q ·) n +
                leibnizConvolution (∑ i, coefficientBlock period (lowerA i) q ·)
                  (blockNorm period J q) n := by
              rw [sum_add_distrib, sum_commutatorConvolution_right, sum_leibnizConvolution_left]
            _ = commutatorConvolution (coefficientBlock period K q) (blockNorm period J q) (n + 1) := by
              rw [commutatorConvolution_succ]
              congr 2 <;> funext l
              · exact (blockNorm_succ J q l).symm
              · exact (coefficientBlock_succ dA lowerA hA q l).symm

end EulerH6Pressure
