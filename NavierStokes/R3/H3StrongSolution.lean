module
public import NavierStokes.R3.H3Curve
import Std.Time.DateTime.Timestamp
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.BoxIntegral.Partition.Tagged
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # The classical H³ solution class on a finite Euclidean slab

Velocity and its spatial jets belong to the genuine H³ completion. Time
differentiation is in L², and the equation holds almost everywhere in space.
Pressure is an arbitrary C¹ spatial potential;
no normalization, support, or bound on the pressure itself is imposed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.H3Comparison

open ProblemStatement

def weakAdvection (u : Space → Space) (du : Fin 3 → Space → Space) (x : Space) : Space :=
  ∑ i, u x i • du i x

def weakLaplacian (ddu : Fin 3 → Fin 3 → Space → Space) (x : Space) : Space :=
  ∑ i, ddu i i x

def weakDivergence (du : Fin 3 → Space → Space) (x : Space) : ℝ := ∑ i, du i x i

/-- The usual strong formulation on a closed time slab, with H³ spatial
regularity and an actual L² time derivative at interior times. -/
structure StrongSolutionOnIcc (ν : ℝ) (f : VelocityField) (a b : ℝ)
    (u : VelocityField) (p : PressureField) where
  time_lt : a < b
  curve : H3Curve u (Icc a b)
  timeDerivative : VelocityField
  timeDerivative_memLp : ∀ t ∈ Ioo a b, MemLp (fun x => timeDerivative (t, x)) 2 volume
  hasDerivAt_velocity : ∀ t (ht : t ∈ Ioo a b),
    HasDerivAt curve.velocityLp
      ((timeDerivative_memLp t ht).toLp (fun x => timeDerivative (t, x))) t
  pressure_C1 : ∀ t ∈ Ioo a b, ContDiff ℝ 1 (fun x => p (t, x))
  divergence_free : ∀ t ∈ Ioo a b,
    ∀ᵐ x ∂volume, weakDivergence (fun i x => curve.first i (t, x)) x = 0
  navier_stokes : ∀ t ∈ Ioo a b, ∀ᵐ x ∂volume,
    timeDerivative (t, x) + weakAdvection (fun x => u (t, x))
        (fun i x => curve.first i (t, x)) x -
      ν • weakLaplacian (fun i j x => curve.second i j (t, x)) x +
      NavierStokes.ProblemStatement.pressureGradient p t x = f (t, x)

/-- A classical H³ solution on a half-open lifespan. The same velocity and
pressure solve the equation on every shorter closed slab. -/
structure ClassicalH3Solution (ν : ℝ) (f : VelocityField) (initial : Space → Space)
    (T : ℝ) (u : VelocityField) (p : PressureField) where
  lifespan_pos : 0 < T
  initial_velocity : ∀ x, u (0, x) = initial x
  on_shorter_interval : ∀ S ∈ Ioo (0 : ℝ) T, StrongSolutionOnIcc ν f 0 S u p

end NavierStokesR3.H3Comparison
