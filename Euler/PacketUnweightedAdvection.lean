module

public import Euler.PacketCylinderLinearTermBudget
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

/-! The literal advection fields obey the same fixed coefficient costs before the final tail split. -/

noncomputable section

namespace EulerPacketCylinderField.CoefficientBudget

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerParameterWordGevrey EulerCylinderScalarPrimitive

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (BC : CoefficientBudget C) {J K : Domain → VectorJet}
  (G : SpatialJetField P T J) (H : SpatialJetField P T K)

theorem slow_unnormalized_bound {R A B} {d e}
    (hG : G.field.WordBound 6 R A d) (hH : H.field.WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) :
    (SpatialJetField.slowAdvection C.inverse G H).WordBound 6 R (BC.slowCost*A*B) (d+e+1) := by
  simpa [(show 9*EulerCylinderPathProduct.productBlockConstant P*
      (3*sobolevCoefficientAmplitude (Fin 4) 6 BC.Rc BC.amplitude*A)*B = BC.slowCost*A*B by
      unfold slowCost multiplierCost
      ring)] using (((hG.multiply C.inverse BC.Rc BC.amplitude BC.Rc_nonneg BC.amplitude_nonneg hA hRc BC.inverse_bound).spatialTransport hH hR (mul_nonneg BC.multiplierCost_nonneg hA : 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) 6 BC.Rc BC.amplitude*A) hB).of_path_eq
      (SpatialJetField.slowAdvection C.inverse G H) rfl)

theorem fast_unnormalized_bound {R A B} {d e}
    (hG : G.field.WordBound 6 R A d) (hH : H.field.WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) :
    (SpatialJetField.fastAdvection C.normal G H).WordBound 6 R (BC.fastCost*A*B) (d+e+1) := by
  simpa [(show 3*EulerCylinderPathProduct.productBlockConstant P*
      (3*sobolevCoefficientAmplitude (Fin 4) 6 BC.Rc BC.amplitude*A)*B = BC.fastCost*A*B by
      unfold fastCost multiplierCost
      ring),Nat.add_assoc] using (((hG.multiply C.normal.normalMatrix BC.Rc BC.amplitude BC.Rc_nonneg BC.amplitude_nonneg hA hRc
            (C.normal.normalMatrix_bound BC.Rc BC.amplitude BC.normal_bound)).scalarProduct (hH.derivative 0) scalarProject (le_of_eq scalarProject_norm) hR (mul_nonneg BC.multiplierCost_nonneg hA : 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) 6 BC.Rc BC.amplitude*A) hB).of_path_eq
          (SpatialJetField.fastAdvection C.normal G H) rfl)

end EulerPacketCylinderField.CoefficientBudget
