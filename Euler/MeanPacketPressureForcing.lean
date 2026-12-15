module
public import Euler.MeanPacketOrbitForcing
public import Euler.MeanPacketForcingProduct
public import Euler.MeanPacketNonlinearForcing
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The actual scalar pressure gradient is an admissible smooth L² field. -/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set EulerSmoothLimit EulerMeanCoefficients EulerMeanScalarPressure
  EulerPacketPointJets EulerPacketProfileRecursion

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

def scalarGradient : VectorField := fun z =>
  gradient (fun x => G.scalar (z.1,(x,z.2.2))) z.2.1

theorem scalarGradient_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.scalarGradient (t,(x,θ)) = (D.F.field t x).adjoint (G.pressureForce (t,(x,θ))) := by
  have h := (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit t).2.2 x
  simpa only [scalarGradient, scalar, pressureForce, Data.clamp_coe] using h

/-- All actual pressure-gradient jets are square-integrable and continuous in time. -/
def scalarGradientForcing : Forcing D G.scalarGradient := by
  let A := SmoothCoefficientPath.map (EulerTransverseGramInverse.realAdjoint (U := Space) (E := Space)) D.F
  have hAdj (M : Space →L[ℝ] Space) :
      EulerTransverseGramInverse.realAdjoint M = M.adjoint := rfl
  apply (G.pressureForceForcing.multiply A).congr
  intro t x θ
  simpa only [A, SmoothCoefficientPath.map_apply, Data.clamp_coe,
    hAdj] using G.scalarGradient_eq t x θ

end EulerMeanPacketProvider.Forcing
