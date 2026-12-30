module
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Exact differential calculus on the auxiliary graph

The physical variables are `(r,t)` and the auxiliary variable is in `ℝ²`.
The graph is `Y(r,t) = r^d • vr + t • vt`, as in Definition 8.1 of the
candidate manuscript. The radial formulas below are stated away from `r = 0`.
All differential operators use Mathlib's actual Fréchet derivatives.
-/

noncomputable section

namespace NavierStokes.GraphCalculus

abbrev Plane := ℝ × ℝ
abbrev Lift := Plane × Plane

/-- The radial coefficient in the exact graph derivative. -/
def radialSpeed (d r : ℝ) : ℝ := d * r ^ (d - 1)

def radialVector (d : ℝ) (vr : Plane) (p : Lift) : Lift :=
  ((1, 0), radialSpeed d p.1.1 • vr)

private def radiusProjection : Lift →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)

/-- This form keeps the exponent arithmetic of the derivative explicit. -/
private def radialAcceleration (d r : ℝ) : ℝ :=
  d * ((d - 1) * r ^ (d - 1 - 1))

private theorem hasFDerivAt_radialVector (d : ℝ) (vr : Plane) (p : Lift)
    (hr : p.1.1 ≠ 0) :
    HasFDerivAt (radialVector d vr)
      ((0 : Lift →L[ℝ] Plane).prod
        (((radialAcceleration d p.1.1) • radiusProjection).smulRight vr)) p := by
  have hrad : HasFDerivAt (fun z : Lift => z.1.1) radiusProjection p :=
    radiusProjection.hasFDerivAt
  have hpow := hrad.rpow_const (p := d - 1) (Or.inl hr)
  have hs : HasFDerivAt (fun z : Lift => radialSpeed d z.1.1)
      (radialAcceleration d p.1.1 • radiusProjection) p := by
    simpa only [radialSpeed, radialAcceleration, Pi.smul_apply, smul_eq_mul, smul_smul] using
      hpow.fun_const_smul d
  exact (hasFDerivAt_const (1, 0) p).prodMk (hs.smul_const vr)

end NavierStokes.GraphCalculus
