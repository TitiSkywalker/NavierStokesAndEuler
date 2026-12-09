module

public import Euler.PacketSourceParameterScales
public import Euler.ParentInitializedRadiusPolynomial
public import Euler.ParentPacketRestriction
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude

@[expose] public section

/-! The source size used by the canonical packet solve is bounded by
one explicit polynomial-exponential envelope, including the base-sized
boundary coefficient and both reciprocal time intervals. -/

noncomputable section

namespace EulerPacketParameterEnvelope

open Real EulerPacketSourceParameterScales EulerPacketUniformFrequencyScales
  EulerPacketSourceScaleSequence EulerPacketSourceScaleChoice EulerParentInitializedRadius
  EulerPacketSourceScales

def constant (Cθ CB Cξ : ℝ) : ℝ := 8+1120*(2*Cθ)^10+CB+Cξ

theorem constant_pos Cθ CB Cξ (hB : 0 ≤ CB) (hξ : 0 ≤ Cξ) :
    0 < constant Cθ CB Cξ := by
  unfold constant
  positivity

theorem source_size_le J D (hJ : 2 ≤ J) X (hX : 1 ≤ X)
    Cθ CB Cξ d c (hθ : 1 ≤ Cθ) (hB : 0 ≤ CB) (hξC : 0 ≤ Cξ)
    (hd : 0 ≤ d) (hc : 1 ≤ c) (hdc : d ≤ c)
    (R : ℕ) (hRc : (R : ℝ)*d ≤ c)
    (hbaseH : X^1000 ≤ exp (X/((J-1 : ℕ) : ℝ)^7))
    (hbaseK : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4))
    n K Ti TiTotal Cp B ξ Θ Ei (hK0 : 0 ≤ K)
    (hK : K ≤ previousFrequency J D X n^d)
    (hTi : Ti ≤ 12/EulerPacketBaseGuardScales.baseHorizon J X)
    (hTiTotal : TiTotal ≤ 12/EulerPacketBaseGuardScales.baseHorizon J X)
    (hBc : B ≤ CB*X^1000) (hξ : ξ ≤ Cξ*K^R)
    (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ sourceTheta J Cθ (scaleSequence J X) n)
    (hEi0 : 0 ≤ Ei) (hEi : Ei ≤ 2*previousShear J X n)
    (hCp : Cp ≤ 560*Θ^10*Ei) :
    parameterSize K Ti TiTotal Cp B (spike J X n) ξ+shear J X n ≤
      parameterEnvelope J (constant Cθ CB Cξ) c 20 1000 X n := by
  let z := predecessorExponent J X n
  let E := exp (c*z)
  let F := polynomialFactor J X n
  have hz : 0 ≤ z := predecessorExponent_nonneg J (by omega) X hX n
  have hE : 1 ≤ E := exponential_one_le J (by omega) X c hX (zero_le_one.trans hc) n
  have hF : 1 ≤ F := polynomialFactor_one J (by omega) X hX n
  have hFF : F ≤ F*E := le_mul_of_one_le_right (zero_le_one.trans hF) hE
  have hEE : E ≤ F*E := le_mul_of_one_le_left (zero_le_one.trans hE) hF
  have hA : exp z ≤ E := exp_le_exp.2 (by nlinarith only [hz,hc])
  have hKd : K ≤ exp (d*z) := hK.trans (previousFrequency_power_le J D hJ X d hX hd hbaseK n)
  have hT := inverse_time_le_factor J (by omega) X hX n
  have hΘbig : Θ ≤ 2*Cθ*((J+n : ℕ) : ℝ)^2*(scaleSequence J X n)^2 :=
    hΘ.trans (sourceTheta_bounds (by omega) hθ
      (fun m => sequence_one_le J (by omega) X hX m) n).2
  have hD : Ei ≤ 2*exp z := hEi.trans
    (mul_le_mul_of_nonneg_left (previousShear_le_exponential J hJ X hX hbaseH n) (by norm_num))
  have hC : ((J+n : ℕ) : ℝ)^20*(scaleSequence J X n)^20 ≤ F :=
    monomial_le_polynomialFactor J (by omega) X hX n 20 20 le_rfl (by decide)
  apply (show parameterSize K Ti TiTotal Cp B (spike J X n) ξ+shear J X n ≤
      constant Cθ CB Cξ*(F*E) by
      unfold parameterSize constant
      linarith only [(one_le_mul_of_one_le_of_one_le hF hE : 1 ≤ F*E),((hKd.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right hdc hz)) : K ≤ E).trans hEE : K ≤ F*E),(hTi.trans (hT.trans (mul_le_mul_of_nonneg_left hFF (by norm_num))) : Ti ≤ 2*(F*E)),(hTiTotal.trans (hT.trans (mul_le_mul_of_nonneg_left hFF (by norm_num))) : TiTotal ≤ 2*(F*E)),(hBc.trans
          (mul_le_mul_of_nonneg_left ((show X^1000 ≤ F by
              have hp := monomial_le_polynomialFactor J (by omega) X hX n 0 1000 (by decide) le_rfl
              simp [pow_zero,one_mul] at hp
              exact (pow_le_pow_left₀ (zero_le_one.trans hX) (sequence_initial_le J (by omega) X (zero_le_one.trans hX) n) 1000).trans hp).trans hFF) hB) : B ≤ CB*(F*E)),((show ξ ≤ Cξ*E by
          apply hξ.trans
          apply mul_le_mul_of_nonneg_left _ hξC
          apply (pow_le_pow_left₀ hK0 hKd R).trans
          rw [← exp_nat_mul]
          apply exp_le_exp.2
          linarith only [mul_le_mul_of_nonneg_right hRc hz]).trans (mul_le_mul_of_nonneg_left hEE hξC) : ξ ≤ Cξ*(F*E)),((spike_inverse_le_exponential J hJ X hX n).trans (hA.trans hEE) : (spike J X n)⁻¹ ≤ F*E),((shear_le_exponential J hJ X hX n).trans (hA.trans hEE) : shear J X n ≤ F*E),(show Cp ≤ (1120*(2*Cθ)^10)*(F*E) by
          calc
            _ ≤ 560*(2*Cθ*((J+n : ℕ) : ℝ)^2*(scaleSequence J X n)^2)^10*(2*exp z) := by
              apply hCp.trans
              gcongr
            _ = (1120*(2*Cθ)^10)*(((J+n : ℕ) : ℝ)^20*(scaleSequence J X n)^20)*exp z := by
              simp [mul_pow]
              ring
            _ ≤ (1120*(2*Cθ)^10)*F*E := by
              gcongr
            _ = _ := by ring)]).trans_eq
  dsimp [F,E,z,parameterEnvelope,polynomialFactor,predecessorExponent]
  ring

end EulerPacketParameterEnvelope
