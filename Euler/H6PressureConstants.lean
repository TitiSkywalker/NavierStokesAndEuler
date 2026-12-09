module

public import Euler.H6PressureInverse
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Internal.Linear
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Explicit polynomial dependence of the fixed-order inverse on coefficient bounds. -/

noncomputable section

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

omit [Fact (0 < period)] in
theorem coefficient_restrict_level {s q n} {A}
    (K : CoefficientJet period directions s A)
    hq (hn : n ≤ q) :
    boundLevel period (CoefficientJet.restrict K q hq) n = boundLevel period K n := by
  induction q generalizing s A n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    simp [boundLevel]
  | succ q ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases K with
      | succ dA lower hd =>
        cases n with
        | zero => simp [boundLevel]
        | succ n =>
          simp [CoefficientJet.restrict, boundLevel]
          exact sum_congr rfl (fun i _ => ih (lower i) (by omega) (by omega))

variable {period}

omit [Fact (0 < period)] in
/-- Uniform coefficient level bounds pass to every immediate derivative subtree. -/
theorem coefficient_child_levels {s} {A : SmoothCoefficient period}
    dA
    (lower : ∀ i, CoefficientJet period directions s (dA i))
    (hd : ∀ i x, (dA i).coefficient x = EulerTransportDerivatives.fieldDerivative period (directions i) A.coefficient x)
    L
    (h : ∀ r ≤ s + 1, boundLevel period (.succ dA lower hd) r ≤ L) i :
    ∀ r ≤ s, boundLevel period (lower i) r ≤ L := by
  intro r hr
  have hs := h (r + 1) (by omega)
  rw [boundLevel] at hs
  exact (single_le_sum (fun j _ => boundLevel_nonneg (lower j)) (mem_univ i)).trans hs

/-- A simple bound used to keep the inverse majorant polynomial at each fixed order. -/
theorem succ_le_three_pow q : q + 1 ≤ 3 ^ q := by
  induction q with
  | zero => norm_num
  | succ q ih => rw [pow_succ]; omega

omit [Fact (0 < period)] in
/-- Every fixed-order coercive inverse constant is bounded by an explicit polynomial in L.
At the source's Sobolev index6 the exponent is729, independent of the external cutoff. -/
theorem pressureConstant_polynomial {q} {A}
    (K : CoefficientJet period directions q A)
    c L (hc : 0 < c) (hL : 1 ≤ L) (hcL : c⁻¹ ≤ L)
    (hcoeff : ∀ r ≤ q, boundLevel period K r ≤ L) :
    K.pressureConstant c ≤ (9 * L) ^ (3 ^ q) := by
  induction q generalizing A with
  | zero =>
    cases K
    simp [CoefficientJet.pressureConstant, pow_zero, pow_one]
    linarith
  | succ q ih =>
    cases K with
    | succ dA lower hd =>
      let K := CoefficientJet.succ dA lower hd
      let B : ℝ := (9 : ℝ) ^ q * L
      let M : ℝ := (9 * L) ^ (3 ^ q)
      have hC : K.truncate.pressureConstant c ≤ M := ih K.truncate (show ∀ r ≤ q, boundLevel period K.truncate r ≤ L by
          intro r hr
          rw [boundLevel_truncate K hr]
          exact hcoeff r (by omega))
      have hB : L ≤ B := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9)) (by linarith : 0 ≤ L)
      have hM : 9 * B ≤ M := by
        calc
          _ = (9 : ℝ) ^ (q + 1) * L := by rw [pow_succ]; ring
          _ ≤ (9 : ℝ) ^ (q + 1) * L ^ (q + 1) :=
            mul_le_mul_of_nonneg_left (show L ≤ L ^ (q + 1) by
                rw [pow_succ]
                simpa [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hL : 1 ≤ L ^ q) (by linarith : 0 ≤ L)) (by positivity)
          _ = (9 * L) ^ (q + 1) := (mul_pow ..).symm
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (succ_le_three_pow q)
      have hA : 0 ≤ K.truncate.pressureConstant c := K.truncate.pressureConstant_nonneg c hc
      calc
        _ = c⁻¹ + ∑ i, K.truncate.pressureConstant c *
            (1 + (lower i).productConstant * K.truncate.pressureConstant c) := by
          rw [CoefficientJet.pressureConstant]
        _ ≤ L + ∑ _i, M * (1 + B * M) :=
          add_le_add hcL (sum_le_sum (fun i _ => (show ∀ i, K.truncate.pressureConstant c *
          (1 + (lower i).productConstant * K.truncate.pressureConstant c) ≤ M * (1 + B * M) by
              intro i
              exact mul_le_mul hC
                (add_le_add le_rfl (mul_le_mul ((fun i => (fun {q : ℕ} {A : SmoothCoefficient period}
                    (K : CoefficientJet period directions q A)
                    L (hL : 0 ≤ L) (hcoeff : ∀ r ≤ q, boundLevel period K r ≤ L) ↦ show K.productConstant ≤ (9 : ℝ) ^ q * L by
                        induction q generalizing A with
                        | zero =>
                          cases K
                          simpa [CoefficientJet.productConstant, boundLevel] using hcoeff 0 (by omega)
                        | succ q ih =>
                          cases K with
                          | succ dA lower hd =>
                            let K := CoefficientJet.succ dA lower hd
                            calc
                              _ = (A.bound : ℝ) + ∑ i,
                                  (K.truncate.productConstant + (lower i).productConstant) := by
                                rw [CoefficientJet.productConstant]
                              _ ≤ L + ∑ _i, ((9 : ℝ) ^ q * L + (9 : ℝ) ^ q * L) :=
                                add_le_add (show (A.bound : ℝ) ≤ L by simpa [boundLevel] using hcoeff 0 (by omega)) (sum_le_sum (fun i _ => add_le_add (ih K.truncate (show ∀ r ≤ q, boundLevel period K.truncate r ≤ L by
                                    intro r hr
                                    rw [boundLevel_truncate K hr]
                                    exact hcoeff r (by omega))) ((fun i => ih (lower i) (coefficient_child_levels dA lower hd L hcoeff i) : ∀ i, (lower i).productConstant ≤ (9 : ℝ) ^ q * L) i)))
                              _ = L + 8 * ((9 : ℝ) ^ q * L) := by simp; ring
                              _ ≤ (9 : ℝ) ^ (q + 1) * L := by rw [pow_succ]; linarith only [(show L ≤ (9 : ℝ) ^ q * L by
                                  simpa [one_mul] using mul_le_mul_of_nonneg_right
                                    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9)) hL)]) (lower i) L (by linarith)
                      (coefficient_child_levels dA lower hd L hcoeff i) : ∀ i, (lower i).productConstant ≤ B) i) hC hA (show 0 ≤ B by linarith)))
                (add_nonneg zero_le_one (mul_nonneg (lower i).productConstant_nonneg hA)) (show 0 ≤ M by dsimp [M]; positivity)) i))
        _ = L + 4 * (M * (1 + B * M)) := by simp
        _ ≤ M ^ 3 := (fun {L B M : ℝ} (hL : 1 ≤ L) (hB : L ≤ B) (hM : 9 * B ≤ M) ↦ show L + 4 * (M * (1 + B * M)) ≤ M ^ 3 by
            have hM9 : 9 ≤ M := by linarith
            linarith only [(show L ≤ M by linarith), (mul_le_mul_of_nonneg_right (show 81 ≤ M ^ 2 by nlinarith only [hM9]) (show 0 ≤ M by linarith)), (mul_le_mul_of_nonneg_right hM (sq_nonneg M)), (show 0 ≤ M ^ 3 by positivity)]) hL hB hM
        _ = (9 * L) ^ (3 ^ (q + 1)) := by dsimp [M]; rw [← pow_mul, pow_succ]

end EulerH6Pressure
