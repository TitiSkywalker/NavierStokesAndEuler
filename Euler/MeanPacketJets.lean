module

public import Euler.MeanPacketConstraints
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The concrete mean inverse in the literal jets used by the packet recursion. -/

noncomputable section

namespace EulerMeanPacketProvider

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanScalarPressure
  EulerMeanVariationalInverse EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

/-- The pressure jet is the ordinary spatial derivative at fixed time and angle. -/
theorem pressureJet_spatial_derivative (p : ScalarField) t x θ
    (hp : DifferentiableAt ℝ (fun y => p (t,y)) (x,θ)) :
    (pressureJet p (t,(x,θ))).2.comp spatialInjection =
      fderiv ℝ (fun y => p (t,(y,θ))) x := by
  have hi : HasFDerivAt (fun y => (y,θ))
      ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const θ x)
  apply ContinuousLinearMap.ext
  intro v
  rw [comp_apply, pressureJet_space]
  simpa [Function.comp_def, comp_apply, prod_apply, id_apply, zero_apply] using (congrArg (fun A => A v) (hp.hasFDerivAt.comp x hi).fderiv).symm

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

theorem slicedJet_time (t : Icc (0 : ℝ) D.T) x θ :
    (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ))).2 timeDirection =
      G.vectorDerivative (t,(x,θ)) :=
  slicedJet_time_eq _ _ _ _ ((uniqueDiffOn_Icc D.T_pos) _ t.property)
    (G.vector_hasDerivWithinAt t x θ)

/-- This is exactly the pointwise mean equation required by the grade recursion. -/
theorem jet_equation (t : Icc (0 : ℝ) D.T) x θ :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ)))+
      slowPressure (D.inverseFrame (t,(x,θ))) (pressureJet G.scalar (t,(x,θ))) =
        raw (t,(x,θ)) := by
  change (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (G.vector (t,(x,θ)))+_ = _
  rw [G.slicedJet_time, (fun FInv
      p t x θ
      (hp : DifferentiableAt ℝ (fun y : Space × ℝ => p (t,y)) (x,θ)) ↦ show slowPressure FInv (pressureJet p (t,(x,θ))) =
        FInv.adjoint (gradient (fun y => p (t,(y,θ))) x) by
      change FInv.adjoint ((toDual ℝ Space).symm ((pressureJet p (t,(x,θ))).2.comp spatialInjection)) = _
      rw [pressureJet_spatial_derivative p t x θ hp]
      rfl) _ G.scalar t x θ
    ((G.scalar_spatial_smooth t).differentiable (by simp) (x,θ))]
  exact G.equation t x θ

theorem scalar_angle_jet t x θ :
    (pressureJet G.scalar (t,(x,θ))).2 angleDirection = 0 := by
  rw [pressureJet_angle]
  change (fderiv ℝ (fun y =>
    pressureScalar D.T D.T_pos.le D.F D.F₁ D.opInv G.solution D.frameLower D.frameLower_pos
      D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t) y.1) (x,θ)) (0,1) = 0
  simpa [Function.comp_def, comp_apply, coe_fst', map_zero] using (congrArg (fun A => A (0,1)) ((((pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
      D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t)).1).differentiable (by simp) x).hasFDerivAt.comp (x,θ) (hasFDerivAt_fst : HasFDerivAt (Prod.fst : Space × ℝ → Space)
      (fst ℝ Space ℝ) (x,θ))).fderiv)

end Forcing

/-- The total operator discharges the literal packet mean-jet interface on admissible inputs. -/
theorem meanSolve_jet_equation D raw (h : Nonempty (Forcing D raw))
    (t : Icc (0 : ℝ) D.T) x θ :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) (meanSolve D raw).1 (t,(x,θ)))+
      slowPressure (D.inverseFrame (t,(x,θ))) (pressureJet (meanSolve D raw).2 (t,(x,θ))) =
        raw (t,(x,θ)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).jet_equation t x θ

end EulerMeanPacketProvider
