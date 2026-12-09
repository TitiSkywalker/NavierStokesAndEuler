module

public import Euler.PacketCylinderCoefficientBounds
public import Euler.PacketCylinderWeightedProduct
public import Euler.PacketCylinderWeightedLinear
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Same-radius normalized bounds for the literal slow and fast packet jet expressions. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketPointJets EulerPacketProfileRecursion EulerCylinderPathProduct
  EulerCylinderScalarPrimitive EulerMeanCoefficients EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

namespace SpatialJetField

variable {P T : ℝ} [Fact (0 < P)] {J K : Domain → VectorJet}
  (G : SpatialJetField P T J) (H : SpatialJetField P T K) (hT : 0 ≤ T)
  (g h b : C(Icc (0 : ℝ) T,ℝ))
  (hg : ∀ t, 0 < g t) (hh : ∀ t, 0 < h t) (hb : ∀ t, 0 < b t)

theorem slowAdvection_normalized_bound
    {inverse} (F : MatrixCoefficient T inverse)
    {R A B} {d e}
    (hG : (G.field.normalized hT g hg).WordBound 6 R A d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    Rc C (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRF : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hF : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath F.path) a‖ ≤ C*majorant Rc 0 n)
    c (hc : 0 ≤ c) (hprofile : ∀ t, |productProfileRatio g h b hb t| ≤ c) :
    ((slowAdvection F G H).normalized hT b hb).WordBound 6 R
      (c*(9*productBlockConstant P*(3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A)*B))
      (d+e+1) := (Field.WordBound.normalized_spatialTransport hT (Field.WordBound.normalized_multiply hT hG F Rc C hRc hC hA hRF hF) hH hR (mul_nonneg (mul_nonneg (by norm_num) (sobolevCoefficientAmplitude_nonneg 6 Rc C hRc hC)) hA : 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A) hB c hc hprofile).of_path_eq _ rfl

theorem fastAdvection_normalized_bound
    {normal} (N : VectorCoefficient T normal)
    {R A B} {d e}
    (hG : (G.field.normalized hT g hg).WordBound 6 R A d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    Rc C (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRN : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath N.path) a‖ ≤ C*majorant Rc 0 n)
    c (hc : 0 ≤ c) (hprofile : ∀ t, |productProfileRatio g h b hb t| ≤ c) :
    ((fastAdvection N G H).normalized hT b hb).WordBound 6 R
      (c*(3*productBlockConstant P*(3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A)*B))
      (d+e+1) := by
  simpa [Nat.add_assoc] using ((Field.WordBound.normalized_scalarProduct hT (Field.WordBound.normalized_multiply hT hG N.normalMatrix Rc C hRc hC hA hRN
        (N.normalMatrix_bound Rc C hN)) (Field.WordBound.normalized_derivative hT hH 0) scalarProject
      (le_of_eq scalarProject_norm) hR (mul_nonneg (mul_nonneg (by norm_num)
          (sobolevCoefficientAmplitude_nonneg 6 Rc C hRc hC)) hA : 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A) hB c hc hprofile).of_path_eq ((fastAdvection N G H).normalized hT b hb) rfl)

end SpatialJetField

namespace Field

variable {P T : ℝ} [Fact (0 < P)] (hT : 0 ≤ T)
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

theorem WordBound.normalized_slowPressure
    {inverse} (F : MatrixCoefficient T inverse)
    p (G : Field P T (pressureGradient p))
    {q d} {R A} (hG : (G.normalized hT g hg).WordBound q R A d)
    Rc C (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hRF : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hF : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath F.path) a‖ ≤ C*majorant Rc 0 n) :
    ((slowPressure F p G).normalized hT g hg).WordBound q R
      (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d := (WordBound.normalized_multiply hT hG F.adjoint Rc C hRc hC hA hRF
      (F.adjoint_bound Rc C hF)).of_path_eq _ rfl

theorem WordBound.normalized_linearPart
    {strain} (M : MatrixCoefficient T strain)
    {raw raw_t} (G : Field P T raw) (H : Field P T raw_t)
    hTpos hd
    s hs
    {q d} {R A B}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (hH : (H.normalized hT g hg).WordBound q R B d)
    Rc C (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hRM : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath M.path) a‖ ≤ C*majorant Rc 0 n) :
    ((linearPart M G H hTpos hd s hs).normalized hT g hg).WordBound q R
      (B+3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d := (normalized_add hT hH (normalized_multiply hT hG M Rc C hRc hC hA hRM hM)).of_path_eq _ rfl

end Field
end EulerPacketCylinderField
