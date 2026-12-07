module

public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.String.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Mathlib
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Countable.Defs
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SProd
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Notation
public import Mathlib.Order.SetNotation
public import Mathlib.Order.TypeTags
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Util.Notation3
public meta import Aesop.BuiltinRules
public meta import Init.BinderPredicates
public meta import Init.Classical
public meta import Init.Core
public meta import Init.Data.Fin.Basic
public meta import Init.Data.Function
public meta import Init.Data.Nat.Basic
public meta import Init.Data.NeZero
public meta import Init.Data.String.Basic
public meta import Init.Data.Zero
public meta import Init.Ext
public meta import Init.Grind.Cases
public meta import Init.Grind.Ext
public meta import Init.Grind.Tactics
public meta import Init.Notation
public meta import Init.NotationExtra
public meta import Init.Prelude
public meta import Mathlib
public meta import Mathlib.Algebra.Field.Defs
public meta import Mathlib.Algebra.Group.Action.Defs
public meta import Mathlib.Algebra.Group.Basic
public meta import Mathlib.Algebra.Group.Defs
public meta import Mathlib.Algebra.Group.DivInvMonoid
public meta import Mathlib.Algebra.Group.Monoid
public meta import Mathlib.Algebra.Group.Pi.Basic
public meta import Mathlib.Algebra.Group.Semigroup
public meta import Mathlib.Algebra.Group.Subgroup.Defs
public meta import Mathlib.Algebra.GroupWithZero.Action.Defs
public meta import Mathlib.Algebra.Module.Defs
public meta import Mathlib.Algebra.Module.LinearMap.Defs
public meta import Mathlib.Algebra.Module.Pi
public meta import Mathlib.Algebra.Ring.Defs
public meta import Mathlib.Algebra.Ring.Hom.Defs
public meta import Mathlib.Analysis.Calculus.ContDiff.Defs
public meta import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public meta import Mathlib.Analysis.Calculus.Deriv.Basic
public meta import Mathlib.Analysis.Calculus.FDeriv.Defs
public meta import Mathlib.Analysis.Calculus.Gradient.Basic
public meta import Mathlib.Analysis.InnerProductSpace.Basic
public meta import Mathlib.Analysis.InnerProductSpace.Defs
public meta import Mathlib.Analysis.InnerProductSpace.PiL2
public meta import Mathlib.Analysis.Normed.Field.Basic
public meta import Mathlib.Analysis.Normed.Group.Constructions
public meta import Mathlib.Analysis.Normed.Group.Continuity
public meta import Mathlib.Analysis.Normed.Group.Defs
public meta import Mathlib.Analysis.Normed.Group.Real
public meta import Mathlib.Analysis.Normed.Group.Uniform
public meta import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public meta import Mathlib.Analysis.Normed.Lp.PiLp
public meta import Mathlib.Analysis.Normed.Lp.WithLp
public meta import Mathlib.Analysis.Normed.Module.Basic
public meta import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public meta import Mathlib.Analysis.Normed.Operator.Basic
public meta import Mathlib.Analysis.Normed.Ring.Basic
public meta import Mathlib.Analysis.RCLike.Basic
public meta import Mathlib.Analysis.RCLike.Lemmas
public meta import Mathlib.Analysis.SpecialFunctions.Pow.Real
public meta import Mathlib.Data.Countable.Defs
public meta import Mathlib.Data.ENNReal.Basic
public meta import Mathlib.Data.ENat.Defs
public meta import Mathlib.Data.Fintype.Basic
public meta import Mathlib.Data.Fintype.EquivFin
public meta import Mathlib.Data.FunLike.Basic
public meta import Mathlib.Data.Nat.Cast.Defs
public meta import Mathlib.Data.Nat.Init
public meta import Mathlib.Data.Nat.Notation
public meta import Mathlib.Data.Real.Basic
public meta import Mathlib.Data.SProd
public meta import Mathlib.Data.Set.Defs
public meta import Mathlib.Data.Set.Operations
public meta import Mathlib.Data.SetLike.Basic
public meta import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public meta import Mathlib.LinearAlgebra.Trace
public meta import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public meta import Mathlib.MeasureTheory.Function.AEEqFun
public meta import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public meta import Mathlib.MeasureTheory.Function.LpSpace.Basic
public meta import Mathlib.MeasureTheory.Integral.Bochner.Basic
public meta import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public meta import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public meta import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public meta import Mathlib.Order.CompleteBooleanAlgebra
public meta import Mathlib.Order.CompletePartialOrder
public meta import Mathlib.Order.Interval.Set.Defs
public meta import Mathlib.Order.Notation
public meta import Mathlib.Order.SetNotation
public meta import Mathlib.Order.TypeTags
public meta import Mathlib.RingTheory.Finiteness.Defs
public meta import Mathlib.Tactic.Basic
public meta import Mathlib.Tactic.ToAdditive
public meta import Mathlib.Tactic.ToDual
public meta import Mathlib.Topology.Algebra.Group.Defs
public meta import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public meta import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public meta import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public meta import Mathlib.Topology.Defs.Basic
public meta import Mathlib.Topology.Defs.Filter
public meta import Mathlib.Topology.EMetricSpace.Defs
public meta import Mathlib.Topology.MetricSpace.Algebra
public meta import Mathlib.Topology.MetricSpace.ProperSpace
public meta import Mathlib.Topology.MetricSpace.Pseudo.Defs
public meta import Mathlib.Topology.UniformSpace.Defs
public meta import Mathlib.Topology.UniformSpace.Real
public meta import Mathlib.Util.Notation3

@[expose] public section

/-
Copyright 2026 The Formal Conjectures Authors.

This file has been modified from its original form in the Formal Conjectures
project.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Solution-side definitions for the Euler Comparator challenge

Adapted from `FormalConjectures/Millenium/NavierStokes.lean` at
https://github.com/google-deepmind/formal-conjectures/blob/8323e878b83fcd7f4a448256069352a265460d75/FormalConjectures/Millenium/NavierStokes.lean

This is the whole-space breakdown alternative specialized to zero viscosity
and zero external force. It retains the source's initial-data decay, joint
smoothness, square integrability, and uniform energy conditions. Velocity and
pressure take position before time. The time derivative at zero is taken
within `[0,∞)`.

These definitions reproduce the independent reference exactly. This module
contains no challenge theorem or proof placeholder and does not import `Euler`.
-/


-- Inline the only needed notation from FormalConjecturesForMathlib.Geometry.3d.
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open ContDiff Set InnerProductSpace MeasureTheory

namespace Euler

/-- The divergence of a vector field, computed as the trace of its derivative. -/
noncomputable def divergence (v : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  (fderiv ℝ v x).trace ℝ ℝ³

local notation "∇⬝" => divergence

/-- Smooth, divergence-free initial velocity. -/
structure InitialVelocityCondition (u₀ : ℝ³ → ℝ³) : Prop where
  div_free : ∀ x, ∇⬝ u₀ x = 0
  smooth : ContDiff ℝ ∞ u₀

/-- Every spatial derivative of the initial velocity decays faster than any polynomial. -/
structure InitialVelocityConditionDecay (u₀ : ℝ³ → ℝ³) : Prop extends
    InitialVelocityCondition u₀ where
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x,
    ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

/-- A global smooth solution of unforced incompressible Euler on ℝ³. -/
structure EulerExistenceAndSmoothness
    (u₀ : ℝ³ → ℝ³) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) : Prop where
  /-- `∂ₜv + (v · ∇)v = -∇p`: viscosity and external force are both zero. -/
  euler : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  div_free : ∀ x, ∀ t ≥ 0, ∇⬝ (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (Function.uncurry p) (Set.univ ×ˢ Set.Ici 0)

/-- The whole-space solution class, retaining the source's finite, uniformly bounded energy. -/
structure EulerExistenceAndSmoothnessR3
    (u₀ : ℝ³ → ℝ³) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) : Prop
    extends EulerExistenceAndSmoothness u₀ v p where
  integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  globally_bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : ℝ³, ‖v x t‖ ^ 2) < E

open scoped ENNReal Topology

/-- The L² equivalence class of a square-integrable function. The fallback makes
this a total function; the solution conditions require square integrability
wherever it is used. -/
noncomputable def toL2 {V : Type*} [NormedAddCommGroup V] (f : ℝ³ → V) :
    Lp V 2 (volume : Measure ℝ³) := by
  classical
  exact if h : MemLp f 2 volume then h.toLp f else 0

/-- A spatially smooth path whose actual spatial derivative tensors belong to L²
and depend continuously on time in L², at every finite order. -/
structure SobolevSmoothOn (I : Set ℝ) (v : ℝ³ → ℝ → ℝ³) : Prop where
  spatial_smooth : ∀ t ∈ I, ContDiff ℝ ∞ (v · t)
  integrable : ∀ t ∈ I, MemLp (v · t) 2
  jets_integrable : ∀ m : ℕ, ∀ t ∈ I, MemLp (iteratedFDeriv ℝ m (v · t)) 2
  continuous : ContinuousOn (fun t => toL2 (v · t)) I
  jets_continuous : ∀ m : ℕ,
    ContinuousOn (fun t => toL2 (iteratedFDeriv ℝ m (v · t))) I

/-- Scalar-pressure Euler on a time set `I` in the original theorem's smooth
Sobolev class. The velocity and its strong time derivative have continuous L²
spatial jets of every order. The Euler equation uses this derivative witness.

As in `IsSmoothScalarEuler`, the time law and scalar-pressure equation are
required at interior times. There is no endpoint derivative condition. We use
`Ico 0 T` for a maximal lifespan and `Icc 0 T` for a closed interval. -/
structure EulerSobolevExistenceAndSmoothnessR3On (I : Set ℝ)
    (u₀ : ℝ³ → ℝ³) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) : Prop where
  div_free : ∀ x, ∀ t ∈ I, ∇⬝ (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : SobolevSmoothOn I v
  pressure_differentiable : ∀ t ∈ interior I, Differentiable ℝ (p · t)
  euler : ∃ w : ℝ³ → ℝ → ℝ³,
    SobolevSmoothOn I w ∧
      (∀ t ∈ interior I,
        HasDerivAt (fun s => toL2 (v · s)) (toL2 (w · t)) t) ∧
      (∀ x, ∀ t ∈ interior I,
        w x t + fderiv ℝ (v · t) x (v x t) = -gradient (p · t) x)

/-- The ordinary curl of a velocity field, expressed through its spatial derivative.
Indices in `Fin 3` are cyclic. -/
noncomputable def vorticity (v : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    (fderiv ℝ v x (EuclideanSpace.single (i + 1) 1)) (i + 2) -
      (fderiv ℝ v x (EuclideanSpace.single (i + 2) 1)) (i + 1))

/-- The sum of the spatial suprema of the velocity norm and derivative operator norm. -/
noncomputable def velocityC1Norm (v : ℝ³ → ℝ³) : ℝ≥0∞ :=
  (⨆ x, ENNReal.ofReal ‖v x‖) + (⨆ x, ENNReal.ofReal ‖fderiv ℝ v x‖)

/-- The spatial supremum of the Euclidean norm of the actual vorticity. -/
noncomputable def vorticityNorm (v : ℝ³ → ℝ³) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal ‖vorticity v x‖


end Euler
