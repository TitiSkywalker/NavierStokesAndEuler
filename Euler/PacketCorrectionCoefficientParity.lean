module

public import Euler.PacketCylinderJetParity
public import Euler.TransversePacketParity
public import Euler.CorrectionAssemblyParity
public import Euler.PacketCorrectionSourceData
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The source deformation symmetries imply the literal parity of the
correction coefficients, including the odd differentiated quadratic term. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketCylinderField EulerPacketProfileRecursion
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)

include hF hM in
theorem frameTime_even t x :
    D.F₁.field t (-x) = D.F₁.field t x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [D.strain_equation, hM, hF]

variable (P : ℝ) [Fact (0 < P)]

include hF in
theorem metricTower_even t x :
    ((metricTower D P).coefficient t).coefficient (-x) =
      ((metricTower D P).coefficient t).coefficient x := by
  simp [metricTower_apply,Prod.fst_neg,D.inverse_even hF]

include hF hM in
theorem linearTower_even t x :
    ((linearTower D P).coefficient t).coefficient (-x) =
      ((linearTower D P).coefficient t).coefficient x := by
  simp [linearTower_apply,Prod.fst_neg,D.inverse_even hF,frameTime_even D hF hM]

include hF in
theorem quadraticTower_odd κ t i x :
    ((quadraticTower D P κ i).coefficient t).coefficient (-x) =
      -((quadraticTower D P κ i).coefficient t).coefficient x := by
  rw [quadraticTower_apply,quadraticTower_apply]
  simp [Prod.fst_neg,D.inverse_even hF,
    (fun {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ ∞ f)
      (he : ∀ x, f (-x) = f x) x ↦ show fderiv ℝ f (-x) = -fderiv ℝ f x by
        simpa [neg_neg] using (congrArg Neg.neg (show fderiv ℝ f x = -fderiv ℝ f (-x) by simpa [Function.comp_def,(funext he : (fun y => f (-y)) = f),comp_neg,comp_id] using (((hf.differentiable (by simp) (-x)).hasFDerivAt).comp x
            ((hasFDerivAt_id (𝕜 := ℝ) x).neg)).fderiv)).symm) (D.F.field t : Space → Space →L[ℝ] Space) (D.F.smooth t) (hF t),
    neg_apply,comp_neg,smul_neg]

end EulerPacketCorrectionCoefficients
