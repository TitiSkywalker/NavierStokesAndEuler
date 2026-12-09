module

public import Euler.LpCylinderTimeWeight
public import Euler.CylinderPathWords
public import Euler.CylinderPotentialPath
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact profile normalization of spatial derivative paths and the vector potential. -/

noncomputable section

namespace EulerCylinderPotential

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderAnglePrimitive
  EulerContinuousTimeWeight EulerParameterWordGevrey EulerMeanCoefficients EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

local instance instNormedAddCommGroupSubtypeAEEqFunLiftDomainVector3LiftMeasureMemAddSubgroupLiftL2_CylinderPotentialWeight : NormedAddCommGroup (LiftL2 P) := inferInstance
local instance instNormedSpaceRealSubtypeAEEqFunLiftDomainVector3LiftMeasureMemAddSubgroupLiftL2_CylinderPotentialWeight : NormedSpace ℝ (LiftL2 P) := inferInstance
local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable (g : C(K,ℝ)) (p : C(K,LiftL2 P))

theorem weighted_orbit (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (weight g p)) := by
  rw [(funext (translate_weight P g · p) : (fun a => pathTranslate P a (weight g p)) =
      fun a => weight g (pathTranslate P a p))]
  exact (weight g).contDiff.comp hp

/-- The entire spatial/angular word commutes with a time-only scalar factor. -/
theorem wordPath_weight (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    {n} (w : Fin n → Fin 4) :
    wordPath P (weight g p) w = weight g (wordPath P p w) := by
  unfold wordPath
  simp only [(funext (translate_weight P g · p) : (fun a => pathTranslate P a (weight g p)) = weight g ∘ (fun a => pathTranslate P a p))]
  exact wordDerivative_comp_clm EulerCylinderSobolev.standardDirection (weight g)
    (fun a => pathTranslate P a p) hp w 0

theorem derivativePath_weight (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    i : derivativePath P (weight g p) i = weight g (derivativePath P p i) :=
  wordPath_weight P g p hp (fun _ => i)

theorem pathPrimitive_weight : pathPrimitive P (weight g p) = weight g (pathPrimitive P p) := by aesop

variable (B : C(K,Space →ᵇ Space →L[ℝ] Space))

theorem fullMultiplier_weight : fullMultiplierMap P B (weight g p) =
    weight g (fullMultiplierMap P B p) := by aesop

theorem potentialPath_weight : potentialPath P B (weight g p) = weight g (potentialPath P B p) := by
  unfold potentialPath
  simp only [pathPrimitive_weight, fullMultiplier_weight]

theorem potentialPath_normalize hg :
    potentialPath P B (normalize g hg p) = normalize g hg (potentialPath P B p) :=
  potentialPath_weight P (reciprocal g hg) p B

/-- The bound applies to the literal quotient Q/g, without any extrema or derivative of g. -/
theorem normalized_potentialPath_block_bound hg
    (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a (normalize g hg p)))
    {ι} [Fintype ι] (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1)
    q Rc C R D (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C*majorant Rc 0 n)
    d (hbp : ∀ n, block directions q
      (fun a => pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    n :
    block directions q (fun a => pathTranslate P a (normalize g hg (potentialPath P B p))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  simp only [← potentialPath_normalize P g p B hg]
  exact potentialPath_block_bound P B hB (normalize g hg p) hp directions hd q Rc C R D
    hRc hC hD hR hbB d hbp n

end EulerCylinderPotential
