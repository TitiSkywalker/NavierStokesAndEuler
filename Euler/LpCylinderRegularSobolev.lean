module

public import Euler.LinearDuhamelSobolevGevrey
public import Euler.LpCylinderRegularForward
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Subtype.Order
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Localized H3 gives actual mixed cylinder L² fixed-Hq forward estimates

The coefficient is the literal bounded matrix field, the homogeneous and
forced solutions are constructed, and the final derivative block is the
actual mixed R³×R translation orbit of the actual solution. A compact support
inside an open subset of the H3 ball supplies only a qualitative neighborhood.
The radius and polynomial constants do not depend on that support margin.
-/

noncomputable section

namespace EulerLpCylinderRegularForward

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients
  EulerLinearDuhamel EulerLinearFundamentalExistence EulerMeanCoefficients
  EulerGevrey EulerParameterWordGevrey
open scoped ContDiff Topology BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype ι]
  (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T) (Ω : Set Space) (hΩ : MeasurableSet Ω)
  (B : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)

local instance instNormedRingContinuousLinearMapRealId_euler_LpCylinderRegularSobolev : NormedRing (V →L[ℝ] V) := inferInstance
local instance instNormedRingBoundedContinuousFunctionSpaceContinuousLinearMapRealId_LpCylinderRegularSobolev : NormedRing (Space →ᵇ V →L[ℝ] V) := inferInstance

local instance instNormedAddCommGroupSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderRegularSobolev : NormedAddCommGroup (CylinderL2 period V) := inferInstance
local instance instNormedSpaceRealSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderRegularSobolev : NormedSpace ℝ (CylinderL2 period V) := inferInstance
local instance instNormedAddCommGroupSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupLpOfNatENNRealSubmoduleRealSupported_LpCylinderRegularSobolev : NormedAddCommGroup (Supported period V Ω hΩ) := inferInstance
local instance instNormedSpaceRealSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupLpOfNatENNRealSubmoduleSupported_LpCylinderRegularSobolev : NormedSpace ℝ (Supported period V Ω hΩ) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderRegularSobolev : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNatSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderRegularSobolev : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupLpENNRealSubmoduleSupported_LpCylinderRegularSobolev : NormedAddCommGroup C(Icc (0 : ℝ) T,Supported period V Ω hΩ) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNatSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupLpENNRealSubmoduleSupported_LpCylinderRegularSobolev : NormedSpace ℝ C(Icc (0 : ℝ) T,Supported period V Ω hΩ) := inferInstance

include hd hg₀ hΩ hB

/-- The constructed fixed-space family has a true fixed-Sobolev word bound
at the base parameter, with the same radius as the data. -/
theorem solutionFamily_block_bound
    (f : C(Icc (0 : ℝ) T,CylinderL2 period V)) (a₀ : CylinderL2 period V)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a a₀))
    (C A D CB Rc R : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB) (hRc : 0 ≤ Rc)
    (hR : 2*forwardSobolevCost ι q T C A D CB Rc*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hBb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) x‖ ≤ CB*majorant Rc 0 n)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ Ω,
      ‖((fundamentalPath T hT B).forward t x).comp
        ((fundamentalPath T hT B).backward s x)‖ ≤ C*g t/g s)
    (d : ℕ)
    (hforce : ∀ n, block directions q (fun a : LiftTangent => pathTranslate period a f) n 0 ≤
      D*majorant R d n)
    (hinitial : ∀ n, block directions q (fun a : LiftTangent => translate period a a₀) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (solutionFamily period T hT Ω hΩ B g hg f a₀) n 0 ≤ majorant R (d+1) n := by
  have hBc : ContDiff ℝ ∞ (coefficientFamily period T Ω hΩ B) :=
    mixedCoefficient_contDiff period Ω hΩ T B hB
  have hBbound (j : ℕ) (a : LiftTangent) :
      ‖iteratedFDeriv ℝ j (coefficientFamily period T Ω hΩ B) a‖ ≤ CB*majorant Rc 0 j :=
    mixedCoefficient_bound period Ω hΩ T B hB j (CB*majorant Rc 0 j) (hBb j) a
  exact weightedSolution_block_gevrey_at directions hd q T hT (coefficientFamily period T Ω hΩ B)
    (evolutionFamily period T hT Ω hΩ B) g hg (translatedForcing period Ω hΩ f) (translatedData period Ω hΩ a₀)
    hBc (translatedForcing_contDiff period Ω hΩ f hf) (translatedData_contDiff period Ω hΩ a₀ ha₀)
    hg₀ C A D CB Rc R hC hA hD hCB hRc hR hBbound 0
    (evolutionFamily_propagator_zero period T hT Ω hΩ B g hg C hC hprop) d
    (fun j => (translatedForcing_block_le period Ω hΩ directions q f hf j 0).trans (hforce j))
    (fun j => (translatedData_block_le period Ω hΩ directions q a₀ ha₀ j 0).trans (hinitial j)) n

/-- The actual cylinder-L² solution has the source's fixed-Hq
external-word bound. H3 is used only on its stated ball of radius one half. -/
theorem source_forward_block_bound
    (K : Set Space) (hK : MeasurableSet K) (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1/2 : ℝ))
    (f : C(Icc (0 : ℝ) T,Supported period V K hK))
    (a₀ : Supported period V K hK)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period K hK f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period V)))
    (C A D CB Rc R : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB) (hRc : 0 ≤ Rc)
    (hR : 2*forwardSobolevCost ι q T C A D CB Rc*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hBb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) x‖ ≤ CB*majorant Rc 0 n)
    (hH3 : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
      ‖((fundamentalPath T hT B).forward t x).comp
        ((fundamentalPath T hT B).backward s x)‖ ≤ C*g t/g s)
    (d : ℕ)
    (hforce : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate period a (includePath period K hK f)) n 0 ≤ D*majorant R d n)
    (hinitial : ∀ n, block directions q (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period V)) n 0 ≤
      A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a (includePath period K hK
      ((constructedEvolution period K hK T hT B).weightedSolution g hg f a₀))) n 0 ≤
      majorant R (d+1) n := by
  let u := solutionFamily period T hT Ω hΩ B g hg (includePath period K hK f) (a₀ : CylinderL2 period V)
  have hu : ContDiff ℝ ∞ u := solutionFamily_contDiff period T hT Ω hΩ B hB g hg (includePath period K hK f)
    (a₀ : CylinderL2 period V) hf ha₀
  have he := solutionFamily_translation_eventually period T hT Ω hΩ B K hK hKc hΩo hsub g hg f a₀
  rw [← block_eq_of_eventuallyEq directions q he n]
  exact (includePath_block_le period Ω hΩ directions q u hu n 0).trans
    (solutionFamily_block_bound period directions hd q T hT Ω hΩ B hB g hg hg₀ (includePath period K hK f)
      (a₀ : CylinderL2 period V) hf ha₀ C A D CB Rc R hC hA hD hCB hRc hR hBb
      (fun t s hst x hx => hH3 t s hst x (hΩball x hx)) d hforce hinitial n)

end EulerLpCylinderRegularForward
