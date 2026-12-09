module

public import Euler.ParentNormalPacketParameters
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The zero-history normal stage has the same fixed parameter envelope
as every positive-history stage. Its actual initial coordinate has norm one. -/

noncomputable section

namespace EulerParentPacketFrames.LabelData

open Set Real EulerSmoothLimit EulerTransverseFrameCoordinates EulerTransversePacketProvider
  EulerPacketSourceGeometry EulerPacketSourceScales EulerPacketSourceScaleChoice
  EulerPacketSourceScaleSequence EulerPacketBaseGuardScales EulerPacketLowConstants
  EulerParentPacketParameterCaps EulerNormalPacketParameters

variable {A : Parent} (L : LabelData A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set Space) (hsupport : IsCompact support)
  (P : ParentFrame (A.transverseData m hm R support hsupport) 0) (G : ForwardGuards P)

omit [CompleteSpace U] in
theorem forwardNormalParameterSize_bound J D (hJ : 2 ≤ J) C X (hC : 1 ≤ C) (hX : 1 ≤ X)
    n Ti
    (hbaseH : X^1000 ≤ exp (X/((J-1 : ℕ) : ℝ)^7))
    (hbaseK : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4))
    (hK : L.K ≤ previousFrequency J D X n^80)
    (hTi : Ti ≤ 12/baseHorizon J X)
    (hBc : H.Bc ≤ gradientConstant*X^1000+2)
    (hL : H.L=EulerMeanHarmonic.boundaryLocalizationC1*H.Bc+1)
    (hΘ : P.horizon ≤ sourceTheta J C (scaleSequence J X) n)
    (hδ : G.δ=spike J X n) (hh : G.hchild=shear J X n)
    (hshear : P.shear=previousShear J X n) :
    L.geometryForwardParameterSize H m hm R support hsupport P G Ti G.initialCoordinate ≤
      envelope J C X n := by
  have hA := baseHorizon_pos J (by omega) (zero_lt_one.trans_le hX)
  change EulerParentInitializedRadius.parameterSize L.K 0 Ti (560*P.horizon^10/P.epsilon)
    H.L G.δ ‖G.initialCoordinate‖+G.hchild ≤ _
  rw [hδ,hh]
  exact (EulerPacketParameterEnvelope.source_size_le J D hJ X hX
      C (boundaryConstant gradientConstant) terminalCap 80 320 hC
      (boundaryConstant_pos gradientConstant gradient_nonneg).le (zero_le_one.trans terminalCap_one)
      (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num) hbaseH hbaseK n
      L.K 0 Ti (560*P.horizon^10/P.epsilon) H.L ‖G.initialCoordinate‖ P.horizon P.epsilon⁻¹
      (zero_le_one.trans L.K_one) (by simpa [rpow_ofNat] using hK)
      (by positivity) hTi (boundary_parameter_bound gradientConstant H.Bc H.L X hX hBc hL) (show ‖G.initialCoordinate‖ ≤ terminalCap*L.K^4 by
          rw [G.initialCoordinate_norm]
          exact one_le_mul_of_one_le_of_one_le terminalCap_one (one_le_pow₀ L.K_one)) (zero_le_one.trans G.horizon_lower) hΘ
      (inv_nonneg.2 G.epsilon_pos.le) (show P.epsilon⁻¹ ≤ 2*previousShear J X n by
          rw [← hshear]
          exact P.epsilon_inv_le_twice_shear G.coupling_lower (hshear.symm ▸ previousShear_one J (by omega) X hX n : 1 ≤ P.shear)) (by rw [div_eq_mul_inv]))

end EulerParentPacketFrames.LabelData
