module

public import Euler.PolynomialCostMajorant
public import Euler.PacketInitializedAllOrderBudget
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Polynomial

@[expose] public section

/-! A single explicit polynomial controls the five scalar costs used by
the actual all-order packet correction. This is a uniform estimate on
primitive source bounds, not a per-parent eventual-frequency assertion. -/

noncomputable section

namespace EulerPacketFiveCost

open EulerPacketCorrectionConstants EulerPacketCorrectionCoefficients
  EulerPacketCorrectionScalar EulerPacketCoarseMajorant EulerPacketCylinderField
  EulerNonlinearEnergyConstants EulerGevreyCorrectionBound EulerGevreyMetricEstimate
  EulerGevreyGrowthCoefficient EulerH6Nonlinear EulerCylinderSobolevSpace
  EulerBaseTransportL2 EulerSobolevTransportCommutator EulerPolynomialCost
  EulerPacketProfileRecursion EulerPacketShiftArithmetic EulerSmoothLimit
open scoped BoundedContinuousFunction

local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
local instance : NormedAddCommGroup (Space →ᵇ (Space →L[ℝ] Space)) := inferInstance
local instance : NormedSpace ℝ (Space →ᵇ (Space →L[ℝ] Space)) := inferInstance

variable (P : ℝ) [Fact (0 < P)]

/-- The growth constant written in inverse-coercivity variables. -/
def rawGrowth (i m f t B M A0 A2 B0 B1 : ℝ) : ℝ :=
  let μ := 1+Real.sqrt 5461*i
  let s := sourceConstant B M
  let tr := transportConstant P B M
  let loss := lossConstant P M
  let k := m*i
  let g0 := (t+4*f^2*i^2)*i^2/2+f*i^2*sobolevEmbeddingConstant P 6*B0
  let g1 := f*i^2*sobolevEmbeddingConstant P 6*μ
  1+g0+g1+k*s+k*((s*(productConstant P 3*B1+A0+2*A2*productConstant P 3*B0)+tr*B0)*μ)+
    k*((s*A2*productConstant P 3+tr)*μ^2)+k*(loss*μ^2)

def growthEnvelope (X : ℝ) : ℝ :=
  rawGrowth P X X X X X X X X (2*velocity X X X) (48*velocity X X X*X)

def inverseRadiusEnvelope (X : ℝ) : ℝ := 1+8*X+4*X^2+X

def fiveEnvelope (X : ℝ) : ℝ :=
  1+tailPolynomialConstant X X X+X+12*growthEnvelope P X*X+
    8*growthEnvelope P X*X*drift X X X*inverseRadiusEnvelope X+
    8*growthEnvelope P X*X*inverseRadiusEnvelope X

def gradePolynomial (n : ℕ) : Polynomial ℝ :=
  3*X^(2*n)*((4*X)^(highShift n)*
    C ((highShift n).factorial : ℝ)^2)

def velocityPolynomial : Polynomial ℝ :=
  X*(gradePolynomial 1+gradePolynomial 2+1)

def driftPolynomial : Polynomial ℝ :=
  2*(3*velocityPolynomial+X*(gradePolynomial 2+2))

def growthPolynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := X
  let μ := 1+C (Real.sqrt 5461)*X
  let s := 1+2*X*(3136*X+1)
  let tr := C (5461*baseTransportConstant P)+
    2688*X*(8*X*C (5460*lowerProductConstant P 3))
  let loss := (4+32*X)*C (productConstant P 3)
  let p := C (productConstant P 3)
  let e := C (sobolevEmbeddingConstant P 6)
  let V := velocityPolynomial
  let k := X*X
  let g0 := (X+4*X^2*X^2)*X^2*C (1/2)+X*X^2*e*(2*V)
  let g1 := X*X^2*e*μ
  1+g0+g1+k*s+k*((s*(p*(48*V*X)+X+2*X*p*(2*V))+tr*(2*V))*μ)+
    k*((s*X*p+tr)*μ^2)+k*(loss*μ^2)

def fivePolynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := X
  let G := growthPolynomial P
  let I := 1+8*X+4*X^2+X
  let tail := (1+163*X)*X^2*(4*X*C ((550 : ℝ)^2))^110
  1+tail+X+12*G*X+8*G*X*driftPolynomial*I+8*G*X*I

omit [Fact (0 < P)] in
theorem gradePolynomial_eval n X :
    (gradePolynomial n).eval X=fixedVelocityGradeCost X X n := by
  unfold gradePolynomial fixedVelocityGradeCost
  rw [eval_mul,eval_mul,eval_ofNat,eval_pow,
    eval_X,eval_mul,eval_pow,eval_mul,
    eval_ofNat,eval_X,eval_pow,eval_C]

omit [Fact (0 < P)] in
theorem velocityPolynomial_eval X : velocityPolynomial.eval X=velocity X X X := by
  unfold velocityPolynomial velocity
  rw [eval_mul,eval_X,eval_add,eval_add,
    gradePolynomial_eval,gradePolynomial_eval,eval_one]

def costConstant : ℝ := coefficientCost (fivePolynomial P)
def costPower : ℕ := (fivePolynomial P).natDegree

theorem fiveEnvelope_power X (hX : 1 ≤ X) :
    fiveEnvelope P X ≤ costConstant P*X^(costPower P) := by
  rw [← (fun X ↦ show (fivePolynomial P).eval X=fiveEnvelope P X by
      unfold fivePolynomial fiveEnvelope inverseRadiusEnvelope tailPolynomialConstant
      dsimp
      simp [eval_add,eval_mul,eval_pow,eval_C,
        eval_X,eval_ofNat,eval_one,(fun X ↦ show (growthPolynomial P).eval X=growthEnvelope P X by
            unfold growthPolynomial growthEnvelope rawGrowth sourceConstant transportConstant lossConstant
            dsimp
            simp [eval_add,eval_mul,eval_pow,eval_C,
              eval_X,eval_ofNat,eval_one,velocityPolynomial_eval]
            ring),(fun X ↦ show driftPolynomial.eval X=drift X X X by
            unfold driftPolynomial drift normal
            rw [eval_mul,eval_ofNat,eval_add,eval_mul,
              eval_ofNat,velocityPolynomial_eval,eval_mul,eval_X,
              eval_add,gradePolynomial_eval,eval_ofNat])])]
  exact (le_abs_self _).trans (eval_bound (fivePolynomial P) X hX)

theorem velocity_mono {R H C X} (hR : 0 ≤ R) (hH : 0 ≤ H) (_hC : 0 ≤ C)
    (hRX : R ≤ X) (hHX : H ≤ X) (hCX : C ≤ X) : velocity R H C ≤ velocity X X X := by
  have hX : 0 ≤ X := hR.trans hRX
  unfold velocity fixedVelocityGradeCost
  gcongr

theorem drift_mono {R H C X} (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hRX : R ≤ X) (hHX : H ≤ X) (hCX : C ≤ X) : drift R H C ≤ drift X X X := by
  have hX : 0 ≤ X := hR.trans hRX
  unfold drift normal
  have hv := velocity_mono hR hH hC hRX hHX hCX
  unfold fixedVelocityGradeCost
  gcongr

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U) (Kc : CorrectionCoefficientBudget D P)

local instance : NormedAddCommGroup C(Set.Icc (0 : ℝ) D.T, Space →ᵇ (Space →L[ℝ] Space)) := inferInstance

theorem growth_eq_raw R H C :
    growth D P Kc R H C = rawGrowth P D.inverseBound (inverseMetricBound D)
      (inverseMetricFirstBound D) (inverseMetricTimeBound D) Kc.B Kc.M Kc.A0 Kc.A2
      (2*velocity R H C) (48*velocity R H C*R) := by
  unfold growth growthCoefficient rawGrowth energyConstant EulerNonlinearEnergyConstants.linearCoefficient EulerNonlinearEnergyConstants.quadraticCoefficient
    lossCoefficient growthBudgetBase growthBudgetSlope metricAmplification
  simp [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  ring

theorem growth_le_envelope R H C X (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hRX : R ≤ X) (hHX : H ≤ X) (hCX : C ≤ X)
    (hi : D.inverseBound ≤ X) (hm : inverseMetricBound D ≤ X)
    (hf : inverseMetricFirstBound D ≤ X) (ht : inverseMetricTimeBound D ≤ X)
    (hB : Kc.B ≤ X) (hM : Kc.M ≤ X) (hA0 : Kc.A0 ≤ X) (hA2 : Kc.A2 ≤ X) :
    growth D P Kc R H C ≤ growthEnvelope P X := by
  have hv := velocity_mono hR hH hC hRX hHX hCX
  have hv0 := velocity_nonneg R H C hR hC
  have hvX : 0 ≤ velocity X X X := hv0.trans hv
  rw [growth_eq_raw]
  exact (fun {i m f t B M A0 A2 B0 B1 X Y0 Y1 : ℝ}
      (hi : 0 ≤ i) _hm (hf : 0 ≤ f) _ht (hB : 0 ≤ B) (hM : 0 ≤ M)
      (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
      (hiX : i ≤ X) (hmX : m ≤ X) (hfX : f ≤ X) (htX : t ≤ X) (hBX : B ≤ X)
      (hMX : M ≤ X) (hA0X : A0 ≤ X) (hA2X : A2 ≤ X) hB0X hB1X ↦ show rawGrowth P i m f t B M A0 A2 B0 B1 ≤ rawGrowth P X X X X X X X X Y0 Y1 by
      have hX : 0 ≤ X := hi.trans hiX
      have hY0 : 0 ≤ Y0 := hB0.trans hB0X
      have hY1 : 0 ≤ Y1 := hB1.trans hB1X
      have hp := productConstant_nonneg P 3
      have hb := baseTransportConstant_nonneg P
      have hl := lowerProductConstant_nonneg P 3
      have he := sobolevEmbeddingConstant_nonneg P 6
      unfold rawGrowth sourceConstant transportConstant lossConstant
      dsimp
      gcongr) D.inverseBound_pos.le (norm_nonneg (inverseMetricCoefficient D).path : 0 ≤ inverseMetricBound D) (norm_nonneg (iteratedFDeriv ℝ 1 (EulerMeanCoefficients.translateCoefficientPath (inverseMetricCoefficient D).path) 0) : 0 ≤ inverseMetricFirstBound D) (norm_nonneg (inverseMetricTimeCoefficient D).path : 0 ≤ inverseMetricTimeBound D)
    Kc.B_nonneg (zero_le_one.trans Kc.M_one_le) Kc.A0_nonneg Kc.A2_nonneg
    (by positivity) (by positivity) hi hm hf ht hB hM hA0 hA2 (by gcongr) (by gcongr)

end EulerPacketFiveCost
