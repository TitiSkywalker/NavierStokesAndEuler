module

public import Euler.GraphPressurePotential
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
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Radial reconstruction of a canonically normalized scalar potential. -/

noncomputable section

namespace EulerCanonicalGraphPotential

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace
open scoped ContDiff

/-- The scalar radial integral of a spatial vector field, based at the origin. -/
def radialPotential (V : Vector3 → Vector3) (x : Vector3) : ℝ :=
  ∫ s in (0 : ℝ)..1, ⟪V (s • x), x⟫_ℝ

/-- The radial integral is normalized to vanish at the origin. -/
theorem radialPotential_zero V : radialPotential V 0 = 0 := by
  simp [radialPotential]

/-- The fundamental theorem of calculus identifies the radial integral with a normalized genuine potential. -/
theorem radialPotential_eq_sub V (hV : Continuous V)
    q (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, gradient q x = V x)
    x : radialPotential V x = q x - q 0 := by
  simpa [radialPotential, one_smul, zero_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (fun s ↦ show HasDerivAt (fun r => q (r • x)) ⟪V (s • x), x⟫_ℝ s by
        simpa [Function.comp_def, id_eq, one_smul, ← inner_gradient_left, hgrad] using (((hq.differentiable (by simp)) (s • x)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_id s).smul_const x))) s) (((hV.comp (continuous_id.smul continuous_const)).inner continuous_const).intervalIntegrable 0 1 : IntervalIntegrable (fun s => ⟪V (s • x), x⟫_ℝ) volume 0 1)

/-- A radial reconstruction of a genuine smooth gradient is itself spatially smooth. -/
theorem radialPotential_smooth V (hV : Continuous V)
    (q : Vector3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, gradient q x = V x) :
    ContDiff ℝ ∞ (radialPotential V) := by
  rw [(funext (radialPotential_eq_sub V hV q hq hgrad) : radialPotential V = fun x => q x - q 0)]
  exact hq.sub contDiff_const

/-- Radial normalization preserves the actual gradient. -/
theorem radialPotential_gradient V (hV : Continuous V)
    (q : Vector3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, gradient q x = V x)
    x : gradient (radialPotential V) x = V x := by
  rw [(funext (radialPotential_eq_sub V hV q hq hgrad) : radialPotential V = fun x => q x - q 0), gradient, fderiv_sub_const]
  exact hgrad x

end EulerCanonicalGraphPotential
