module

public import NavierStokes.R3.H3Energy
public import NavierStokes.R3.H3StrongSolution
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! # Weak–strong comparison in the ordinary H³ class -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison
open scoped ContDiff Topology BigOperators InnerProductSpace

open ProblemStatement
open NavierStokes.ProblemStatement (pressureGradient)

private theorem advection_sub u v du dv x :
    weakAdvection u du x - weakAdvection v dv x =
      weakAdvection (fun x => u x - v x) du x +
        weakAdvection v (fun i x => du i x - dv i x) x := by simp [weakAdvection, PiLp.sub_apply, sub_smul, smul_sub, Finset.sum_sub_distrib]

end NavierStokesR3.H3Comparison
