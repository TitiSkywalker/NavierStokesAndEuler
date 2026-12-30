module
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Topology.ContinuousMap.Polynomial
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Canonical heat pressure in the radius coordinate

The canonical pressure in the regular coordinate `s = r ^ 2 / 2` is exactly
the radius tail integral of the squared heat amplitude divided by the radius.
-/

noncomputable section

open Set MeasureTheory

namespace NavierStokes.LocalHeatPressure

private theorem radiusChange_image {r : ℝ} (hr : 0 < r) :
    (fun ρ : ℝ => ρ ^ 2 / 2) '' Ioi r = Ioi (r ^ 2 / 2) := by
  ext s
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    change r < ρ at hρ
    change r ^ 2 / 2 < ρ ^ 2 / 2
    nlinarith
  · intro hs
    change r ^ 2 / 2 < s at hs
    have hs0 : 0 < s := by
      have hr2 := sq_nonneg r
      linarith
    refine ⟨Real.sqrt (2 * s), ?_, ?_⟩
    · have hsq := Real.sq_sqrt (show 0 ≤ 2 * s by positivity)
      have hnonneg := Real.sqrt_nonneg (2 * s)
      change r < Real.sqrt (2 * s)
      nlinarith
    · dsimp only
      rw [Real.sq_sqrt (by positivity)]
      ring

private theorem radiusChange_deriv (r ρ : ℝ) :
    HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) ρ (Ioi r) ρ := by
  simpa using (((hasDerivAt_id ρ).pow 2).div_const 2).hasDerivWithinAt (s := Ioi r)

private theorem radiusChange_injOn {r : ℝ} (hr : 0 < r) :
    InjOn (fun ρ : ℝ => ρ ^ 2 / 2) (Ioi r) := by
  intro x hx y hy hxy
  change r < x at hx
  change r < y at hy
  change x ^ 2 / 2 = y ^ 2 / 2 at hxy
  nlinarith

end NavierStokes.LocalHeatPressure
