module

public import Euler.PacketCommonScaleChoice
public import Euler.ParentRenewalParameters
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra

@[expose] public section

/-! Fixed summable envelopes for actual geometric renewal. The analytic
envelope uses the constant sequence a=2, so its summability does not assume
bounds for the future, not-yet-constructed geometric couplings. -/

noncomputable section

namespace EulerParentRenewalScale

open Set Real Filter EulerScale EulerPacketMovingFrame EulerPacketSourceScales
  EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence EulerPacketSourceScaleActual
  EulerPacketSourceScaleGuards EulerPacketSourceScaleBounds EulerPacketPressureScale
open scoped Topology

def maximumError (J D : ℕ) (C c X : ℝ) : ℕ → ℝ :=
  geometryErrorCost J D C c X (fun _ => 2)

def errorConstant (CF : ℝ) : ℝ := 30000000*neighborStabilityConstant*CF^2

def renewalCost (J D : ℕ) (C c CF X : ℝ) (n : ℕ) : ℝ :=
  3000/scaleSequence J X n+errorConstant CF*maximumError J D C c X n

theorem errorConstant_nonneg (CF : ℝ) : 0 ≤ errorConstant CF := by
  unfold errorConstant
  positivity [neighborStabilityConstant_ge]

theorem maximumError_series {J D : ℕ} {C c X δ : ℝ}
    (hb : ActualBounds J D C c X δ) : SmallSeries (maximumError J D C c X) δ :=
  hb.coefficient (fun _ => 2) (fun _ => by norm_num) (fun _ => le_rfl)

theorem scaleSequence_double (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 0 < X) (n : ℕ) :
    2*scaleSequence J X n ≤ scaleSequence J X (n+1) := by
  rw [scaleSequence_succ]
  exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ ((J+n : ℕ) : ℝ)^2 by nlinarith only [(show (2 : ℝ) ≤ (J+n : ℕ) by exact_mod_cast (show 2 ≤ J+n by omega))]) (quadratic_growth_pos J (by omega) (scaleSequence J X) hX (scaleSequence_succ J X) n).le

theorem scale_series {f : ℕ → ℝ} {δ : ℝ} (hf : SmallSeries f δ) (C : ℝ) (hC : 0 ≤ C) :
    SmallSeries (fun n => C*f n) (C*δ) := by
  refine ⟨fun n => mul_nonneg hC (hf.nonneg n),hf.summable.mul_left C,?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.total_le hC

theorem renewal_series {J D : ℕ} (hJ : 2 ≤ J) {C c CF X δ : ℝ} (hX : 0 < X)
    (hb : ActualBounds J D C c X δ) :
    SmallSeries (renewalCost J D C c CF X) (6000/X+errorConstant CF*δ) := by
  convert (add_series (scale_series ((fun (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 0 < X) ↦ show SmallSeries (fun n => 1/scaleSequence J X n) (2/X) by
        apply (show SmallSeries (fun n => (1/X)*(1/2 : ℝ)^n) (2/X) by
            refine ⟨fun n => by positivity,summable_geometric_two.mul_left (1/X),?_⟩
            rw [tsum_mul_left,tsum_geometric_two]
            exact le_of_eq (by ring)).mono
        · intro n
          have hx := quadratic_growth_pos J (by omega) (scaleSequence J X) hX (scaleSequence_succ J X) n
          positivity
        · exact (fun (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 0 < X) (n : ℕ) ↦ show 1/scaleSequence J X n ≤ (1/X)*(1/2 : ℝ)^n by
            induction n with
            | zero => simp only [scaleSequence_zero,pow_zero,mul_one,le_refl]
            | succ n ih =>
              calc
                _ ≤ 1/(2*scaleSequence J X n) := (one_div_le_one_div_of_le (by positivity [(quadratic_growth_pos J (by omega) (scaleSequence J X) hX (scaleSequence_succ J X)) n] : 0 < 2*scaleSequence J X n)
                    (scaleSequence_double J hJ X hX n))
                _ = (1/2)*(1/scaleSequence J X n) := by ring
                _ ≤ (1/2)*((1/X)*(1/2 : ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
                _ = _ := by rw [pow_succ]; ring) J hJ X hX) J hJ X hX) 3000 (by norm_num))
      (scale_series (maximumError_series hb) (errorConstant CF) (errorConstant_nonneg CF))) using 1
  · aesop
  · ring

/-- Enlarge only the final base scale; the starting index and every
previously chosen cost specification remain unchanged. -/
theorem renewal_series_small {J D : ℕ} (hJ : 2 ≤ J) {C c CF X δ η : ℝ}
    (hX : 0 < X) (hδ : 0 ≤ δ) (hη : 0 < η) (hb : ActualBounds J D C c X δ)
    (hfloor : 12000/η ≤ X) (hsmall : 2*(1+errorConstant CF)*δ ≤ η) :
    SmallSeries (renewalCost J D C c CF X) η := (renewal_series hJ hX hb).weaken (by linarith only [((div_le_iff₀ hX).2 (by linarith only [((div_le_iff₀ hη).1 hfloor)]) : 6000/X ≤ η/2),(show errorConstant CF*δ ≤ η/2 by linarith only [hsmall,hδ])])

/-- This uses only the coupling at the present stage. -/
theorem physical_error_le_maximum {ι : Type*} (G : PhysicalGeometryData ι)
    (J D : ℕ) (hJ : 1 ≤ J) (C c CF X a : ℝ) (hC : 1 ≤ C) (hCF : 1 ≤ CF)
    (hX : 1 ≤ X) (ha : a ≤ 2) (n : ℕ)
    (heps : G.ε=epsilon J X a n)
    (htheta : G.Θ ≤ sourceTheta J C (scaleSequence J X) n)
    (hG : G.G ≤ CF*(1+olderShear J X n))
    (hd : G.d ≤ priorError J D X n+neighborError J D X c n) :
    G.error*G.Θ^40 ≤ CF^2*maximumError J D C c X n := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hthetaOne := (sourceTheta_bounds hJ hC (quadratic_growth_one_le J hJ (scaleSequence J X) hX (scaleSequence_succ J X)) n).1
  have he0 : 0 ≤ epsilon J X 2 n := Real.sqrt_nonneg _
  simpa only [maximumError,geometryErrorCost,mul_assoc] using (mul_le_mul (show G.error ≤ CF^2*geometryError J D C c X (fun _ => 2) n by
      unfold PhysicalGeometryData.error geometryError
      dsimp only
      linarith only [(show G.ε*G.Θ*(4*G.G)^2 ≤
        CF^2*(epsilon J X 2 n*sourceTheta J C (scaleSequence J X) n*
          (4*(1+olderShear J X n))^2) by
          calc
            _ ≤ epsilon J X 2 n*sourceTheta J C (scaleSequence J X) n*
                (4*(CF*(1+olderShear J X n)))^2 :=
              mul_le_mul (mul_le_mul (show G.ε ≤ epsilon J X 2 n by
                  rw [heps]
                  apply Real.sqrt_le_sqrt
                  exact div_le_div_of_nonneg_right ha (previousShear_pos J hXp n).le) htheta G.Theta_pos.le he0)
                (pow_le_pow_left₀ (by positivity [G.G_lower])
                  (mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 4)) 2)
                (sq_nonneg _) (mul_nonneg he0 (zero_le_one.trans hthetaOne : 0 ≤ sourceTheta J C (scaleSequence J X) n))
            _ = _ := by ring),(hd.trans (le_mul_of_one_le_left (G.d_nonneg.trans hd) (one_le_pow₀ hCF)) : G.d ≤ CF^2*(priorError J D X n+neighborError J D X c n))]) ((pow_le_pow_left₀ G.Theta_pos.le htheta 40).trans (pow_le_pow_right₀ hthetaOne (by omega)) : G.Θ^40 ≤ sourceTheta J C (scaleSequence J X) n^60) (pow_nonneg G.Theta_pos.le 40) (mul_nonneg (sq_nonneg CF) (geometryError_nonneg J D C c X (fun _ => 2) n (zero_le_one.trans hC) hXp)))

theorem coupling_polynomial_le {ι : Type*} (G : PhysicalGeometryData ι) :
    G.y^4+G.σ^2*G.y^2+8*G.σ*G.y^3 ≤ 10*G.y := by
  have hy1 : G.y ≤ 1 := G.y_small.trans (by norm_num)
  have hs1 : G.σ ≤ 1 := G.sigma_small.trans (by norm_num)
  linarith only [(show G.y^4 ≤ G.y by
      simpa only [pow_succ,one_mul] using (mul_le_mul_of_nonneg_right (pow_le_one₀ G.y_pos.le hy1 (n := 3)) G.y_pos.le)),(mul_le_mul (pow_le_one₀ G.sigma_pos.le hs1 : G.σ^2 ≤ 1) (show G.y^2 ≤ G.y by nlinarith only [G.y_pos,hy1]) (sq_nonneg G.y) (by norm_num : (0 : ℝ) ≤ 1)),(mul_le_mul hs1 (show G.y^3 ≤ G.y by
          simpa only [pow_succ,one_mul] using (mul_le_mul_of_nonneg_right (pow_le_one₀ G.y_pos.le hy1 (n := 2)) G.y_pos.le)) (pow_nonneg G.y_pos.le 3) (by norm_num : (0 : ℝ) ≤ 1))]

theorem actual_errors_le_cost {ι : Type*} (G : PhysicalGeometryData ι)
    (J D : ℕ) (hJ : 2 ≤ J) (C c CF X a : ℝ) (hC : 1 ≤ C) (hCF : 1 ≤ CF)
    (hX : 1 ≤ X) (ha : a ≤ 2) (n : ℕ)
    (heps : G.ε=epsilon J X a n)
    (htheta : G.Θ ≤ sourceTheta J C (scaleSequence J X) n)
    (hG : G.G ≤ CF*(1+olderShear J X n))
    (hd : G.d ≤ priorError J D X n+neighborError J D X c n)
    (hy : G.y=(scaleSequence J X (n+1))⁻¹)
    (hsigma : G.σ*scaleSequence J X n ≤ 2) :
    G.couplingError ≤ renewalCost J D C c CF X n ∧
      G.tiltError ≤ renewalCost J D C c CF X n := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hx := quadratic_growth_pos J (by omega) (scaleSequence J X) hXp (scaleSequence_succ J X) n
  have hnorm : 30000000*neighborStabilityConstant*G.error*G.Θ^40 ≤
      errorConstant CF*maximumError J D C c X n := by
    unfold errorConstant
    linarith only [(mul_le_mul_of_nonneg_left (physical_error_le_maximum G J D (by omega) C c CF X a hC hCF hX ha n
        heps htheta hG hd) (show 0 ≤ 30000000*neighborStabilityConstant by positivity [neighborStabilityConstant_ge]))]
  have hyp := mul_le_mul_of_nonneg_left (show G.y ≤ 1/scaleSequence J X n by
      rw [hy,← one_div]
      exact one_div_le_one_div_of_le hx ((by linarith only [hx] : scaleSequence J X n ≤ 2*scaleSequence J X n).trans
          (scaleSequence_double J hJ X hXp n) : scaleSequence J X n ≤ scaleSequence J X (n+1))) (by norm_num : (0 : ℝ) ≤ 10)
  have hsp := mul_le_mul_of_nonneg_left ((le_div_iff₀ hx).2 hsigma : G.σ ≤ 2/scaleSequence J X n) (by norm_num : (0 : ℝ) ≤ 1500)
  have hi : 0 ≤ 1/scaleSequence J X n := (one_div_pos.2 hx).le
  constructor
  · unfold PhysicalGeometryData.couplingError renewalCost
    simp only [div_eq_mul_inv,one_mul] at hyp hi ⊢
    linarith only [(coupling_polynomial_le G),hyp,hnorm,hi]
  · unfold PhysicalGeometryData.tiltError renewalCost
    simp only [div_eq_mul_inv] at hsp ⊢
    linarith only [hsp,hnorm]

/-- Optional explicit extra cost for the next activation. The existing
parent-square cost also controls it after multiplication by 2*CF+1. -/
def activationCostSpec (CF : ℝ) (hCF : 1 ≤ CF) : CostSpec where
  d := 1
  B := 7
  N := 5
  a := 5
  b := 1
  c := 2
  C := 2*CF+1
  p := 0
  q := 0
  d_le_two := by norm_num
  a_nonneg := by norm_num
  a_lt_B := by norm_num
  a_le_N := by norm_num
  b_pos := zero_lt_one
  C_pos := by linarith

theorem activation_ratio_le {J D : ℕ} (hJ : 1 ≤ J) {C c CF X δ : ℝ}
    (hCF : 1 ≤ CF) (hX : 1 ≤ X) (hb : ActualBounds J D C c X δ)
    (e : ℝ) (he : e ≤ 1) (n : ℕ) :
    (CF*(1+previousShear J X n)+e)/shear J X n ≤
      (activationCostSpec CF hCF).cost J (scaleSequence J X) n := by
  have hp := (fun (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) ↦ show 1 ≤ previousShear J X n by
      cases n with
      | zero => exact one_le_pow₀ hX
      | succ n =>
        apply Real.one_le_exp
        exact div_nonneg (zero_le_one.trans (quadratic_growth_one_le J hJ (scaleSequence J X) hX (scaleSequence_succ J X) n)) (pow_nonneg (Nat.cast_nonneg _) 5)) J hJ X hX n
  have hd := div_le_div_of_nonneg_right (show CF*(1+previousShear J X n)+e ≤ (2*CF+1)*(previousShear J X n)^2 by linarith only [(mul_le_mul_of_nonneg_left (show 1+previousShear J X n ≤ 2*(previousShear J X n)^2 by linarith only [hp,sq_nonneg (previousShear J X n-1)]) (zero_le_one.trans hCF)),(he.trans (one_le_pow₀ hp) : e ≤ (previousShear J X n)^2)]) (show 0 ≤ shear J X n from (Real.exp_pos _).le)
  rw [(fun (J : ℕ) (CF : ℝ) (hCF : 1 ≤ CF) (x : ℕ → ℝ) (n : ℕ) ↦ show (activationCostSpec CF hCF).cost J x n=(2*CF+1)*parentSquareRatio J x n by
      unfold parentSquareRatio
      rw [sourceParentSquareRatio_eq]
      simp only [activationCostSpec,CostSpec.cost,monomialCost,pow_zero,mul_one,one_mul])]
  rw [(show (2*CF+1)*(previousShear J X n)^2/shear J X n=
      (2*CF+1)*((previousShear J X n)^2/shear J X n) by ring)] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left
      (actualParentRatio_le J hJ X (zero_lt_one.trans_le hX) hb.initial_shear n)
      (by positivity : 0 ≤ 2*CF+1))

theorem activation_smallness {J D : ℕ} (hJ : 1 ≤ J) {C c CF X δ ζ : ℝ}
    (hCF : 1 ≤ CF) (hX : 1 ≤ X) (hb : ActualBounds J D C c X δ)
    (hs : SmallSeries ((activationCostSpec CF hCF).cost J (scaleSequence J X)) ζ)
    (e : ℝ) (he : e ≤ 1) (n : ℕ) :
    CF*(1+previousShear J X n)+e ≤ ζ*shear J X n := (div_le_iff₀ (Real.exp_pos _)).1 ((activation_ratio_le hJ hCF hX hb e he n).trans (hs.term_le n))

end EulerParentRenewalScale
