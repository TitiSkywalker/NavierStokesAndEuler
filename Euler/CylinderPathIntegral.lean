module

public import Euler.ContinuousTimeIntegral
public import Euler.LpCylinderTranslation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude

@[expose] public section

/-! Initial time integration commutes with the genuine mixed cylinder action. -/

noncomputable section

namespace EulerCylinderPathIntegral

open Set ContinuousLinearMap EulerLpCylinderTranslation EulerLiftedGradientSpace
  EulerVolterraConvolution EulerContinuousTimeIntegral
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (T : ℝ) (hT : 0 ≤ T)

theorem integral_translate (p : C(Icc (0 : ℝ) T,CylinderL2 P V)) a :
    integral T hT (pathTranslate P a p) = pathTranslate P a (integral T hT p) := by
  apply ContinuousMap.ext
  intro t
  apply (translate P a).intervalIntegral_comp_comm (extendPath T hT p)

theorem integral_orbit_contDiff (p : C(Icc (0 : ℝ) T,CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (integral T hT p)) := by
  convert ((integral (E := CylinderL2 P V) T hT).contDiff.comp hp) using 1
  funext a
  exact (integral_translate P T hT p a).symm

theorem orbit_contDiff_of_derivative
    (p q : C(Icc (0 : ℝ) T,CylinderL2 P V))
    (hq : ContDiff ℝ ∞ (fun a => pathTranslate P a q))
    (hd : ∀ t,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (hzero : p ⟨0,le_rfl,hT⟩ = 0) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a p) := by
  rw [(show p = integral T hT q by
      apply ContinuousMap.ext
      intro t
      simpa [extendPath,projIcc_of_mem hT t.property,
        projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩),hzero,zero_add] using (eq_initial_add_integral T hT q (extendPath T hT p) hd t))]
  exact integral_orbit_contDiff P T hT q hq

end EulerCylinderPathIntegral
