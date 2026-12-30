module
public import NavierStokes.PeriodicIntegration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import NavierStokes.ProblemStatement
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

private def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

private theorem unitPi_eq (n : ℕ) :
    Measure.pi (fun _ : Fin n => unitMeasure) = volume.restrict (Icc 0 1) := by
  unfold unitMeasure
  rw [← Measure.restrict_pi_pi]
  congr 1
  ext x
  simp [Set.mem_Icc, Pi.le_def]

private theorem integrable_unitPi {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g (Measure.pi (fun _ : Fin n => unitMeasure)) := by
  rw [unitPi_eq]
  exact hg.integrableOn_Icc

end NavierStokesR3.H3Embedding
