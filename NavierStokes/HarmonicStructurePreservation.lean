module

public import NavierStokes.HarmonicWaveInteraction
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# Structure preserved by actual harmonic block addition

The carrier-retaining sum is the actual `HarmonicWaveInteraction.addBlock`.
Smoothness of its input coefficient functions justifies linearity of the
Fréchet derivatives in the cylindrical divergence. No output divergence
condition, nonzero frequency, or nonzero angular frequency is assumed.
-/

noncomputable section

namespace NavierStokes.HarmonicStructurePreservation

open Set
open HarmonicCalculus HarmonicFields WeightedClasses HarmonicWaveInteraction
open scoped Topology ContDiff

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem withCarrier_eq {a b : CorrectionState.HarmonicBlock D}
    (hfrequency : b.frequency = a.frequency) (hphase : b.phase = a.phase)
    (hangular : b.angularFrequency = a.angularFrequency) : withCarrier a b = b := by
  cases a
  cases b
  simp at *
  cases hfrequency
  cases hphase
  cases hangular
  rfl

theorem amplitude_contDiffOn {U} {b : CorrectionState.HarmonicBlock D}
    (hb : ∀ n i, HarmonicResidual.SmoothCoefficients U (b.velocity n i))
    j n i :
    ContDiffOn ℝ ∞ (amplitude b j n · i) U :=
  (hb n i).realCoefficients j

theorem singleMode_contDiffOn {U} {b : CorrectionState.HarmonicBlock D}
    (hb : ∀ n i, HarmonicResidual.SmoothCoefficients U (b.velocity n i))
    (hphase : ∀ n, ContDiffOn ℝ ∞ (b.phase n) U)
    j n i :
    ContDiffOn ℝ ∞ (singleMode b j n · i) (HarmonicResidual.liftDomain U) := by
  apply HarmonicResidual.field_smoothOn (Φ := b.phase n) _ (hphase n)
  intro l
  change ContDiffOn ℝ ∞ ((Finsupp.single j (amplitude b j n · i)) l) U
  by_cases hlj : j = l
  · simp_all [Finsupp.single_eq_same, amplitude_contDiffOn]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hlj)]
    exact contDiffOn_const

/-- Actual addition of two smooth solenoidal blocks on a common carrier
preserves the same primitive solenoidality condition on the same strip. -/
theorem modeSolenoidal_addBlock {s}
    {c} {a b : CorrectionState.HarmonicBlock D}
    (hfrequency : b.frequency = a.frequency) (hphase_eq : b.phase = a.phase)
    (hangular : b.angularFrequency = a.angularFrequency)
    (ha : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (a.velocity n i))
    (hb : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (b.velocity n i))
    (hphase : ∀ n, ContDiffOn ℝ ∞ (a.phase n) s.domain)
    (hda : ModeSolenoidal s c a) (hdb : ModeSolenoidal s c b) :
    ModeSolenoidal s c (addBlock a b) := by
  apply (fun {s : StripData D}
      {c : CorrectionState.Context D} {a b : CorrectionState.HarmonicBlock D}
      (ha : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (a.velocity n i))
      (hb : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (b.velocity n i))
      (hphase : ∀ n, ContDiffOn ℝ ∞ (a.phase n) s.domain)
      (hda : ModeSolenoidal s c a) (hdb : ModeSolenoidal s c (withCarrier a b)) ↦ show ModeSolenoidal s c (addBlock a b) by
      intro j hj n p hp
      have hnb := (HarmonicResidual.liftDomain_open s.isOpen_domain).mem_nhds (⟨hp, mem_univ _⟩ : p ∈ HarmonicResidual.liftDomain s.domain)
      have hsb (i : Fin 3) : DifferentiableAt ℝ (singleMode (withCarrier a b) j n · i) p :=
        ((singleMode_contDiffOn (b := withCarrier a b) hb hphase j n i).contDiffAt hnb).differentiableAt (by simp)
      rw [(fun (a b : CorrectionState.HarmonicBlock D) j n ↦ show singleMode (addBlock a b) j n = singleMode a j n + singleMode (withCarrier a b) j n by
          funext p i
          simp only [singleMode, HarmonicResidual.vectorField, field, evaluate_single, Pi.add_apply]
          have amplitude_withCarrier (a b : CorrectionState.HarmonicBlock D) (j : ℤ) (n : ℕ) :
              amplitude (withCarrier a b) j n = amplitude b j n := rfl
          rw [(fun (a b : CorrectionState.HarmonicBlock D) j n ↦ show amplitude (addBlock a b) j n = amplitude a j n + amplitude b j n by
              funext x i
              simp only [amplitude, blockAmplitude_addBlock, Pi.add_apply, HarmonicMeanInteraction.coeff_add]), amplitude_withCarrier]
          simp only [addBlock, withCarrier, Pi.add_apply, add_mul]), (fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          R (Vr Vθ Vz : E → E) {a b : E → ComplexVector} {x : E}
          (ha : ∀ i, DifferentiableAt ℝ (a · i) x)
          (hb : ∀ i, DifferentiableAt ℝ (b · i) x) ↦ show cylindricalDivergence R Vr Vθ Vz (a + b) x =
            cylindricalDivergence R Vr Vθ Vz a x + cylindricalDivergence R Vr Vθ Vz b x by
          simp only [cylindricalDivergence, Pi.add_apply,
            along_add _ (ha 0) (hb 0), along_add _ (ha 1) (hb 1), along_add _ (ha 2) (hb 2),
            smul_add]
          abel) _ _ _ _ (fun i ↦ ((((singleMode_contDiffOn ha hphase j n i).contDiffAt hnb).differentiableAt (by simp)) : DifferentiableAt ℝ (singleMode a j n · i) p)) hsb,
        hda j hj n p hp, hdb j hj n p hp, add_zero]) ha hb hphase hda
  rw [withCarrier_eq hfrequency hphase_eq hangular]
  exact hdb

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The velocity zero-mode condition is preserved coefficientwise, as an
identity of actual coefficient functions. -/
theorem zeroMode_addBlock {a b : CorrectionState.HarmonicBlock D}
    (ha : ZeroMode a) (hb : ZeroMode b) : ZeroMode (addBlock a b) := by
  intro n i
  change (a.velocity n i + b.velocity n i) 0 = 0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha n i, hb n i, add_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Pressure has the same algebraic preservation without any derivative
or regularity assumptions. -/
theorem zeroPressure_addBlock {a b : CorrectionState.HarmonicBlock D}
    (ha : ∀ n, a.pressure n 0 = 0) (hb : ∀ n, b.pressure n 0 = 0) :
    ∀ n, (addBlock a b).pressure n 0 = 0 := by
  intro n
  change (a.pressure n + b.pressure n) 0 = 0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha n, hb n, add_zero]

end NavierStokes.HarmonicStructurePreservation
