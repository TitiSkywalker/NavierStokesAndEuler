import NavierStokes.R3.H3Energy
import NavierStokes.R3.H3StrongSolution

/-! # Weak–strong comparison in the ordinary H³ class -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison

open ProblemStatement
open NavierStokes.ProblemStatement (pressureGradient)

private theorem advection_sub (u v : Space → Space) (du dv : Fin 3 → Space → Space) (x : Space) :
    weakAdvection u du x - weakAdvection v dv x =
      weakAdvection (fun x => u x - v x) du x +
        weakAdvection v (fun i x => du i x - dv i x) x := by
  simp only [weakAdvection, PiLp.sub_apply, sub_smul, smul_sub,
    Finset.sum_sub_distrib]
  abel

end NavierStokesR3.H3Comparison
