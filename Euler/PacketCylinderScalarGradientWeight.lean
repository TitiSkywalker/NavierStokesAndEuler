module

public import Euler.CylinderPotentialWeight
public import Euler.PacketCylinderScalarGradientBounds
public import Euler.CylinderConstantMapBounds
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

/-! Pressure-gradient bounds after literal time-profile division, with no profile extrema or time derivative. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderConstantMap
  EulerCylinderScalarPrimitive EulerCylinderSmoothOrbit EulerCylinderPotential
  EulerCylinderSobolev EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight
  EulerPacketProfileRecursion
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem pathMap_timeWeight
    {E F} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (g : C(K,ℝ)) p :
    pathMap P L (weight g p) = weight g (pathMap P L p) := by aesop

variable (p : C(K,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))

include hp in
theorem scalarWeightedOrbit (g : C(K,ℝ)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (weight g p)) := by
  rw [(funext (translate_weight P g · p) : (fun a => pathTranslate P a (weight g p)) =
      weight g ∘ (fun a => pathTranslate P a p))]
  apply (weight g).contDiff.comp hp

include hp in
theorem scalarGradientPath_weight (g : C(K,ℝ)) :
    scalarGradientPath (weight g p) = weight g (scalarGradientPath p) := by
  unfold scalarGradientPath
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  simp only [pathMap_timeWeight, derivativePath_weight P g (pathMap P scalarEmbed p) (pathMap_orbit_contDiff P scalarEmbed p hp) i.succ]

include hp in
theorem scalarGradientPath_normalize (g : C(K,ℝ)) hg :
    scalarGradientPath (normalize g hg p) = normalize g hg (scalarGradientPath p) :=
  scalarGradientPath_weight p hp (reciprocal g hg)

include hp in
theorem scalarGradientPath_normalized_majorant (g : C(K,ℝ)) hg
    q R A d
    (hb : ∀ n, block standardDirection q
      (fun a => pathTranslate P a (normalize g hg p)) n 0 ≤ A*majorant R d n)
    n :
    block standardDirection q
      (fun a => pathTranslate P a (normalize g hg (scalarGradientPath p))) n 0 ≤
        (3*A)*majorant R (d+1) n := by
  simp only [← scalarGradientPath_normalize p hp g hg]
  exact scalarGradientPath_majorant (normalize g hg p)
    (scalarWeightedOrbit p hp (reciprocal g hg)) q R A d hb n

end EulerPacketCylinderField
