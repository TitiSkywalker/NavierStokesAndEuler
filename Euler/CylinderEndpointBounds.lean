module
public import Euler.CylinderEndpointUnitBounds
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
The actual primary endpoint map at arbitrary terminal amplitude. These
fixed-Hq external-word estimates retain the same radius for every amplitude
and shift. The radius guards depend only on the coefficient budget.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients.EndpointBudget

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerGevrey EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D : Coefficients T U E} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : EndpointBudget D ι q) (directions : ι → LiftTangent)
  (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y))
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hYb : ∀ n, block directions q (fun a : LiftTangent => translate P a Y) n 0 ≤ A*majorant L.R d n)

include hdir hY hA hYb

end EulerCylinderDirichlet.Coefficients.EndpointBudget
