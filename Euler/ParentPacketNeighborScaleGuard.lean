module

public import Euler.PacketSourceScaleActual
public import Euler.ParentPacketNeighborPolynomial
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The computed neighboring-label cost fits the source's monomial
majorant under fixed degree and constant guards. Thus the small support
scale discharges the literal neighbor comparison in the geometry step. -/

noncomputable section

namespace EulerParentNeighborCost

theorem polynomial_le_monomial (A K Ti H k h : ℝ) n q c
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hTi : 0 ≤ Ti) (hH : 0 ≤ H)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hKk : K ≤ k^q) (hTik : Ti ≤ k^q) (hHh : H ≤ h)
    (hcost : A*4^n ≤ k) (hc : q*n+1 ≤ c) (hn : n ≤ c) :
    A*(1+K+Ti+H)^n ≤ k^c*h^c := by
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hkq : 1 ≤ k^q := one_le_pow₀ hk
  have hkk : k^q ≤ k^q*h := le_mul_of_one_le_right (zero_le_one.trans hkq : 0 ≤ k^q) hh
  calc
    _ ≤ A*(4*k^q*h)^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 1+K+Ti+H ≤ 4*k^q*h by linarith only [(one_le_mul_of_one_le_of_one_le hkq hh : 1 ≤ k^q*h),hKk.trans hkk,hTik.trans hkk,hHh.trans (le_mul_of_one_le_left hh0 hkq : h ≤ k^q*h)]) n) hA
    _ = (A*4^n)*(k^(q*n)*h^n) := by simp [mul_pow]; ring
    _ ≤ k*(k^(q*n)*h^n) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = k^(q*n+1)*h^n := by rw [pow_succ]; ring
    _ ≤ k^c*h^c := mul_le_mul (pow_le_pow_right₀ hk hc) (pow_le_pow_right₀ hh hn)
      (pow_nonneg hh0 n) (pow_nonneg (zero_le_one.trans hk : 0 ≤ k) c)

end EulerParentNeighborCost

namespace EulerParentPacketFrames.LabelData

open Set EulerSmoothLimit EulerTransverseFrameCoordinates EulerTransversePacketProvider
  EulerPacketSourceGeometry EulerParentNeighborCost EulerPacketSourceScaleSequence
  EulerPacketSourceScaleActual

variable {G : Parent} (L : LabelData G)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set Space) (hS : IsCompact S) (H : LowBounds G)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (P : ParentFrame (G.transverseData m hm R S hS) τ)
  (Ti CM CH : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti)
  (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) (ha : 1/2 ≤ P.a) (hH : 1 ≤ P.shear)

include hτ1 hTi hCM hCH ha hH in
theorem neighborScaleCost_monomial k q c
    (hk : 1 ≤ k) (hKk : L.K ≤ k^q) (hTik : Ti ≤ k^q)
    (hcost : (constant*(2*(1+CM+CH))^degree)*4^degree ≤ k)
    (hc : q*degree+1 ≤ c) (hn : degree ≤ c) :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH ≤ k^c*P.shear^c := by
  have hA := constant_pos
  exact (L.neighborScaleCost_low_polynomial m hm R S hS H τ hτ hτT P Ti CM CH
    hτ1 hTi hCM hCH ha hH).trans
      (polynomial_le_monomial
        (constant*(2*(1+CM+CH))^degree)
        L.K Ti P.shear k P.shear degree q c (by positivity)
        (zero_le_one.trans L.K_one) ((inv_pos.2 hτ).le.trans hTi)
        (zero_le_one.trans hH) hk hH hKk hTik le_rfl hcost hc hn)

include hτ1 hTi hCM hCH ha hH in
theorem neighbor_error_of_source_scales J D X ρ j q c
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hshear : P.shear=previousShear J X j)
    (hk : 1 ≤ previousFrequency J D X j)
    (hKk : L.K ≤ previousFrequency J D X j^q) (hTik : Ti ≤ previousFrequency J D X j^q)
    (hcost : (constant*(2*(1+CM+CH))^degree)*4^degree ≤
      previousFrequency J D X j)
    (hc : q*degree+1 ≤ c) (hn : degree ≤ c)
    (hscale : G.ell ≤ supportScale J X j) :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH*G.ell*ρ ≤
      neighborError J D X (c : ℝ) j := by
  have hA : 0 ≤ previousFrequency J D X j^c*P.shear^c :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hk) c) (pow_nonneg (zero_le_one.trans hH) c)
  calc
    _ ≤ (previousFrequency J D X j^c*P.shear^c)*G.ell*ρ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (L.neighborScaleCost_monomial m hm R S hS H τ hτ hτT P Ti CM CH
          hτ1 hTi hCM hCH ha hH (previousFrequency J D X j) q c hk hKk hTik hcost hc hn) G.ell_pos.le) hρ
    _ ≤ (previousFrequency J D X j^c*P.shear^c)*G.ell := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hρ1 (mul_nonneg hA G.ell_pos.le)
    _ ≤ (previousFrequency J D X j^c*P.shear^c)*supportScale J X j :=
      mul_le_mul_of_nonneg_left hscale hA
    _ = neighborError J D X (c : ℝ) j := by
      simp [neighborError,Real.rpow_natCast,hshear]
      ring

end EulerParentPacketFrames.LabelData
