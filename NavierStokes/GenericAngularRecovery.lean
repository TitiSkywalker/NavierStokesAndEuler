module

public import NavierStokes.GenericSolenoidalRealization
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

noncomputable section

namespace NavierStokes.GenericSolenoidalRealization

open Set Filter ProblemStatement AxisymmetricFields DirectAngularDiagonal
open scoped Topology ContDiff BigOperators

private def radialFactor (w : SpaceTime) (p : ProfilePoint) : ℝ :=
  Real.sqrt (p.2.1 / radialEnergy w.2)

/-- A local section of the cylindrical coordinate map through the given
off-axis Cartesian point, retaining its angular direction. -/
private def radialSection (w : SpaceTime) (p : ProfilePoint) : SpaceTime :=
  (p.1, AxisymmetricResidual.pack (radialFactor w p * w.2 0)
    (radialFactor w p * w.2 1) p.2.2)

private theorem radialFactor_at {w} (hw : 0 < radialEnergy w.2) :
    radialFactor w (profilePoint w.1 w.2) = 1 := by
  simp [radialFactor, profilePoint, div_self hw.ne', Real.sqrt_one]

private theorem radialSection_at {w} (hw : 0 < radialEnergy w.2) :
    radialSection w (profilePoint w.1 w.2) = w := by
  refine Prod.ext ?_ ?_
  · rfl
  ext i
  fin_cases i <;> simp [radialSection, radialFactor, profilePoint, div_self hw.ne']

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
private theorem profile_radialSection {w} (hw : 0 < radialEnergy w.2)
    {p} (hp : 0 < p.2.1) :
    profilePoint (radialSection w p).1 (radialSection w p).2 = p := by
  have hs : radialFactor w p ^ 2 = p.2.1 / radialEnergy w.2 :=
    Real.sq_sqrt (div_pos hp hw).le
  refine Prod.ext ?_ ?_
  · rfl
  exact Prod.ext (show radialEnergy (radialSection w p).2 = p.2.1 by
      simp [radialEnergy, radialSection, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one]
      calc
        _ = radialFactor w p ^ 2 * radialEnergy w.2 := by unfold radialEnergy; ring
        _ = p.2.1 := by rw [hs, div_mul_cancel₀ _ hw.ne']) (AxisymmetricResidual.pack_two _ _ _)

private theorem radialSection_smoothAt {w} (hw : 0 < radialEnergy w.2) :
    ContDiffAt ℝ ∞ (radialSection w) (profilePoint w.1 w.2) := by
  have hs : ContDiffAt ℝ ∞ (radialFactor w) (profilePoint w.1 w.2) := by
    apply (contDiffAt_snd.fst.div_const (radialEnergy w.2)).sqrt
    change (profilePoint w.1 w.2).2.1 / radialEnergy w.2 ≠ 0
    norm_num [profilePoint, div_self hw.ne']
  exact contDiffAt_fst.prodMk (show ContDiffAt ℝ ∞ (fun p => AxisymmetricResidual.pack
      (radialFactor w p * w.2 0) (radialFactor w p * w.2 1) p.2.2)
      (profilePoint w.1 w.2) by
      unfold AxisymmetricResidual.pack
      exact (((hs.mul contDiffAt_const).smul contDiffAt_const).add
        ((hs.mul contDiffAt_const).smul contDiffAt_const)).add
          (contDiffAt_snd.snd.smul contDiffAt_const))

end NavierStokes.GenericSolenoidalRealization
