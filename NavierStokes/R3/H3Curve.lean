module
import Mathlib.Analysis.BoxIntegral.Partition.Tagged
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.L2Space
public import NavierStokes.R3.H3Approximation
import NavierStokes.R3.H3WeakEmbedding
public import NavierStokes.R3.ProblemStatement
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import NavierStokes.R3.CompactEnergy
import NavierStokes.R3.H3Embedding
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Curves in the genuine whole-space H³ topology

The topology is the finite product of the ordinary L² topologies of the
velocity and every weak coordinate derivative through order three. The weak
jets come from one smooth compact approximation at each time.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokesR3.H3Comparison

open ProblemStatement H3Embedding

/-- A continuous H³ curve, with its continuous spatial representative and
genuine weak derivative jets. Continuity is in the actual L² spaces. -/
structure H3Curve (u : VelocityField) (s : Set ℝ) where
  first : Fin 3 → VelocityField
  second : Fin 3 → Fin 3 → VelocityField
  third : Fin 3 → Fin 3 → Fin 3 → VelocityField
  spatial_continuous : ∀ t ∈ s, Continuous (fun x => u (t, x))
  approximation : ∀ t ∈ s, H3Approximation (fun x => u (t, x))
    (fun i x => first i (t, x)) (fun i j x => second i j (t, x))
    (fun i j k x => third i j k (t, x))
  velocity_continuous : Continuous (fun t : s =>
    ((approximation t t.property).memLp).toLp (fun x => u (t, x)))
  first_continuous : ∀ i, Continuous (fun t : s =>
    ((approximation t t.property).derivative_memLp i).toLp (fun x => first i (t, x)))
  second_continuous : ∀ i j, Continuous (fun t : s =>
    ((approximation t t.property).second_memLp i j).toLp (fun x => second i j (t, x)))
  third_continuous : ∀ i j k, Continuous (fun t : s =>
    ((approximation t t.property).third_memLp i j k).toLp (fun x => third i j k (t, x)))

namespace H3Curve

variable {u : VelocityField} {s : Set ℝ}

private theorem continuous_squareEnergy {ι : Type*} [TopologicalSpace ι]
    {f : ι → Space → Space} (hf : ∀ t, MemLp (f t) 2 volume)
    (hc : Continuous (fun t => (hf t).toLp (f t))) :
    Continuous (fun t => squareEnergy (f t)) := by
  have he : (fun t => squareEnergy (f t)) = fun t => ‖(hf t).toLp (f t)‖ ^ 2 :=
    funext (fun t => squareEnergy_eq_norm_toLp (hf t))
  rw [he]
  exact hc.norm.pow 2

/-- The L² velocity curve, extended by zero off its time set. The extension
is only used at times where the time set contains a neighborhood. -/
def velocityLp (h : H3Curve u s) (t : ℝ) : Lp Space 2 (volume : Measure Space) := by
  classical
  exact if ht : t ∈ s then (h.approximation t ht).memLp.toLp (fun x => u (t, x)) else 0

end H3Curve

end NavierStokesR3.H3Comparison
