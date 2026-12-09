module

public import Euler.ParentPacketHistoryPolynomial
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.PacketActivationSourceData
open Real

@[expose] public section

/-! A fixed polynomial controls the full actual neighboring-label cost,
including the normal normalization and the selected terminal datum. The
small label scale is kept outside this polynomial. -/

noncomputable section

namespace EulerParentNeighborCost

open EulerPacketParentLabelBounds EulerParentHistoryCost EulerPolynomialCost
  EulerTransverseActivationSelection

def formula (F V R Hist Ei Hi CM CH : ℝ) : ℝ :=
  27*F^2*V*R+27*F^2*R*(1+F)*Ei+
    16*Hist*(5+64*CM^2+2*CH)*(1+3*F^2)*Hi*Ei

def envelope (K Ti Ei Hi CM CH : ℝ) : ℝ :=
  formula (frameAmplitude K) (gradientAmplitude K) (coefficientRadius K)
    (labelHistoryConstant*(1+K+Ti)^labelHistoryPower) Ei Hi CM CH

def polynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let V := Polynomial.C embeddingCost*X^2
  let F := 1+V
  let R := 1024+4*X
  let Hist := Polynomial.C labelHistoryConstant*X^labelHistoryPower
  27*F^2*V*R+27*F^2*R*(1+F)*X+
    16*Hist*(5+64*X^2+2*X)*(1+3*F^2)*X*X

def constant : ℝ := coefficientCost polynomial
def degree : ℕ := polynomial.natDegree

theorem constant_pos : 0 < constant := coefficientCost_pos _

theorem polynomial_eval P :
    polynomial.eval P = formula (frameAmplitude P) (gradientAmplitude P) (1024+4*P)
      (labelHistoryConstant*P^labelHistoryPower) P P P P := by
  simp [polynomial,formula,frameAmplitude,gradientAmplitude]

theorem envelope_power K Ti Ei Hi CM CH
    (hK : 0 ≤ K) (hTi : 0 ≤ Ti) (hEi : 0 ≤ Ei) (hHi : 0 ≤ Hi)
    (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) :
    envelope K Ti Ei Hi CM CH ≤ constant*(1+K+Ti+Ei+Hi+CM+CH)^degree := by
  let P := 1+K+Ti+Ei+Hi+CM+CH
  have hKP : K ≤ P := by dsimp [P]; linarith
  have hD : 1+K+Ti ≤ P := by dsimp [P]; linarith
  have hB := embeddingCost_nonneg
  have hC := labelHistoryConstant_pos
  have hV : gradientAmplitude K ≤ gradientAmplitude P := by
    unfold gradientAmplitude
    gcongr
  have hF : frameAmplitude K ≤ frameAmplitude P := add_le_add (le_refl (1 : ℝ)) hV
  have hR : coefficientRadius K ≤ 1024+4*P := by
    unfold coefficientRadius
    apply max_le <;> linarith
  have hA : labelHistoryConstant*(1+K+Ti)^labelHistoryPower ≤
      labelHistoryConstant*P^labelHistoryPower := by gcongr
  exact (show envelope K Ti Ei Hi CM CH ≤ polynomial.eval P by
      rw [polynomial_eval]
      exact (fun {F V R Hist Ei Hi CM CH F' V' R' Hist' Ei' Hi' CM' CH' : ℝ}
        (hF : 0 ≤ F) (hV : 0 ≤ V) (hR : 0 ≤ R) (hA : 0 ≤ Hist)
        (hEi : 0 ≤ Ei) (hHi : 0 ≤ Hi) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH)
        (hFF : F ≤ F') (hVV : V ≤ V') (hRR : R ≤ R') (hHH : Hist ≤ Hist')
        (hEE : Ei ≤ Ei') (hII : Hi ≤ Hi') (hMM : CM ≤ CM') (hCC : CH ≤ CH') ↦ show formula F V R Hist Ei Hi CM CH ≤ formula F' V' R' Hist' Ei' Hi' CM' CH' by
          have hF0 := hF.trans hFF
          have hV0 := hV.trans hVV
          have hR0 := hR.trans hRR
          have hH0 := hA.trans hHH
          have hE0 := hEi.trans hEE
          have hI0 := hHi.trans hII
          have hM0 := hCM.trans hMM
          have hC0 := hCH.trans hCC
          unfold formula
          gcongr) (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K)
        (coefficientRadius_nonneg K) (by positivity) hEi hHi hCM hCH
        hF hV hR hA (show Ei ≤ P by dsimp [P]; linarith) (show Hi ≤ P by dsimp [P]; linarith) (show CM ≤ P by dsimp [P]; linarith) (show CH ≤ P by dsimp [P]; linarith)).trans ((le_abs_self _).trans (eval_bound polynomial P (show 1 ≤ P by dsimp [P]; linarith)))

end EulerParentNeighborCost

namespace EulerPacketSourceGeometry.ParentFrame

open EulerSmoothLimit EulerTransversePacketProvider

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {τ : ℝ} (P : ParentFrame D τ)

theorem epsilon_inv_le_twice_shear (ha : 1/2 ≤ P.a) (hH : 1 ≤ P.shear) :
    P.epsilon⁻¹ ≤ 2*P.shear := by
  rw [epsilon,← sqrt_inv,inv_div]
  calc
    _ ≤ sqrt (2*P.shear) := sqrt_le_sqrt ((div_le_iff₀ (by linarith only [ha] : 0 < P.a)).2
      (by linarith only [mul_le_mul_of_nonneg_left ha (zero_le_one.trans hH : 0 ≤ P.shear)]))
    _ ≤ 2*P.shear := sqrt_le_iff.2 ⟨by positivity,
      by linarith only [hH,sq_nonneg (P.shear-1)]⟩

end EulerPacketSourceGeometry.ParentFrame

namespace EulerParentPacketFrames.LabelData

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerPacketParentLabelBounds EulerGevrey EulerTransverseFrameCoordinates
  EulerTransversePacketProvider EulerPacketActivationHistory EulerPacketNormalizedPrimary
  EulerPacketSourceGeometry EulerPacketMovingFrame EulerPacketCrossProduct
  EulerTransverseActivationSelection EulerParentHistoryCost EulerParentNeighborCost

variable {G : Parent} (L : LabelData G)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set Space) (hS : IsCompact S) (H : LowBounds G)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (P : ParentFrame (G.transverseData m hm R S hS) τ)
  (Ti CM CH : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti)
  (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) (hshear : 0 < P.shear) (heps : 0 < P.epsilon)

include hτ1 hTi hCH hshear heps in
theorem neighborScaleCost_envelope :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH ≤
      envelope L.K Ti P.epsilon⁻¹ P.shear⁻¹ CM CH := by
  let D := G.transverseData m hm R S hS
  have hK : 0 ≤ L.K := zero_le_one.trans L.K_one
  have hD : 0 ≤ Ti := (inv_pos.2 hτ).le.trans hTi
  have hF : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude L.K := by
    intro t x
    change ‖G.frame.field t x‖ ≤ frameAmplitude L.K
    simpa [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
      Nat.cast_one,pow_zero,mul_one,one_pow] using (L.frame_scaled_bound 0 t x)
  have hFn := frameAmplitude_nonneg L.K
  have hG := D.inverseBound_pos
  have hH := D.inverseBound_le_of_frame (frameAmplitude L.K) hFn G.frame_det hF
  have hI : (P.rayScale hτ hτT)⁻¹ ≤ 1+frameAmplitude L.K :=
    ((D.activationRayScale_bounds ⟨τ,hτ.le,hτT.le⟩ _ (show ‖cross (unit (P.m τ)) (unit (P.v τ))‖=1 by
        exact (frame_orthonormal (unit (P.m τ)) (unit (P.v τ))
          (unit_inner_self (P.ray_nonzero τ ⟨le_rfl,hτT.le⟩))
          (unit_inner_self (P.velocity_nonzero τ ⟨le_rfl,hτT.le⟩))
          (unit_inner_zero (P.tangent τ ⟨le_rfl,hτT.le⟩))).norm_eq_one 2)).2.2).trans (D.frameBound_le_of_frame (frameAmplitude L.K) hFn hF)
  have hC := (L.initialHistoryDifferenceScaleCost_bound m hm R S hS H τ hτ hτT
    Ti hτ1 hTi).trans (labelHistoryEnvelope_power L.K Ti hK hD)
  have hB : 0 ≤ L.initialHistoryDifferenceScaleCost m hm R S hS H τ hτ hτT := by
    nlinarith only [(historyLabelDifferenceCost_nonneg (G.historyOn H m hm R S hS τ hτ hτT)),(L.initial_history_derivative_scale m hm R S hS H τ hτ hτT),(G.ell_pos)]
  have hR := coefficientRadius_nonneg L.K
  have hV := gradientAmplitude_nonneg L.K
  have hE := Guards.rayScale_pos hτ hτT P
  have hA := labelHistoryConstant_pos
  rw [(show L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH =
      L.strainDifferenceCost+3*L.normalDifferenceCost*(P.rayScale hτ hτT)⁻¹*P.epsilon⁻¹+
      16*(L.initialHistoryDifferenceScaleCost m hm R S hS H τ hτ hτT)*
        (5+64*CM^2+2*CH)*D.inverseBound*P.shear⁻¹*P.epsilon⁻¹ by
      unfold neighborScaleCost ParentFrame.terminalBound activationConstant
      simp [div_eq_mul_inv]
      ring)]
  unfold envelope formula strainDifferenceCost normalDifferenceCost
  calc
    _ ≤ 27*(frameAmplitude L.K)^2*gradientAmplitude L.K*coefficientRadius L.K+
        3*(9*(frameAmplitude L.K)^2*coefficientRadius L.K)*(1+frameAmplitude L.K)*P.epsilon⁻¹+
        16*(labelHistoryConstant*(1+L.K+Ti)^labelHistoryPower)*
          (5+64*CM^2+2*CH)*(1+3*(frameAmplitude L.K)^2)*P.shear⁻¹*P.epsilon⁻¹ := by
      gcongr
    _ = _ := by ring

include hτ1 hTi hCM hCH hshear heps in
theorem neighborScaleCost_polynomial :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH ≤
      constant*
        (1+L.K+Ti+P.epsilon⁻¹+P.shear⁻¹+CM+CH)^degree := (L.neighborScaleCost_envelope m hm R S hS H τ hτ hτT P Ti CM CH hτ1 hTi hCH hshear heps).trans
    (envelope_power L.K Ti P.epsilon⁻¹ P.shear⁻¹ CM CH (zero_le_one.trans L.K_one)
      ((inv_pos.2 hτ).le.trans hTi) (inv_nonneg.2 heps.le) (inv_nonneg.2 hshear.le) hCM hCH)

include hτ1 hTi hCM hCH in
/-- With the actual activation scales, only the positive shear itself is
needed as a polynomial variable. CM and CH remain fixed low constants. -/
theorem neighborScaleCost_low_polynomial (ha : 1/2 ≤ P.a) (hH : 1 ≤ P.shear) :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH ≤
      (constant*(2*(1+CM+CH))^degree)*
        (1+L.K+Ti+P.shear)^degree := by
  have hK : 0 ≤ L.K := zero_le_one.trans L.K_one
  have hA : 0 ≤ Ti := (inv_pos.2 hτ).le.trans hTi
  have hHp : 0 < P.shear := zero_lt_one.trans_le hH
  have hEp : 0 < P.epsilon := sqrt_pos.2 (div_pos (show 0 < P.a by linarith only [ha]) hHp)
  have hab : 1+L.K+Ti+P.epsilon⁻¹+P.shear⁻¹+CM+CH ≤
      2*(1+CM+CH)*(1+L.K+Ti+P.shear) := by
    linarith only [(P.epsilon_inv_le_twice_shear ha hH),(inv_le_one_of_one_le₀ hH : P.shear⁻¹ ≤ 1),hK,hA,(mul_le_mul_of_nonneg_left (show 1 ≤ 1+L.K+Ti+P.shear by linarith only [hK,hA,hH]) (show 0 ≤ CM+CH by positivity)),hCM,hCH]
  have hA0 : 0 ≤ 1+L.K+Ti+P.epsilon⁻¹+P.shear⁻¹+CM+CH := by positivity
  have hC := constant_pos
  calc
    _ ≤ constant*
        (1+L.K+Ti+P.epsilon⁻¹+P.shear⁻¹+CM+CH)^degree :=
      L.neighborScaleCost_polynomial m hm R S hS H τ hτ hτT P Ti CM CH hτ1 hTi hCM hCH hHp hEp
    _ ≤ constant*
        (2*(1+CM+CH)*(1+L.K+Ti+P.shear))^degree := by gcongr
    _ = _ := by rw [mul_pow]; ring

end EulerParentPacketFrames.LabelData
