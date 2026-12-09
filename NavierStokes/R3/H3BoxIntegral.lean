module

public import NavierStokes.R3.H3Definitions
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

private theorem integrable_unitPi {n} {g : (Fin n → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g (Measure.pi (fun _ => unitMeasure)) := by
  rw [(fun n ↦ show Measure.pi (fun _ : Fin n => unitMeasure) = volume.restrict (Icc 0 1) by
      unfold unitMeasure
      rw [← Measure.restrict_pi_pi]
      congr 1
      ext x
      simp [mem_Icc, Pi.le_def])]
  exact hg.integrableOn_Icc

end NavierStokesR3.H3Embedding
