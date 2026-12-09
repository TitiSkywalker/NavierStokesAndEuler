module

public import NavierStokes.ActualParticularCoherence
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
open Complex

@[expose] public section

/-!
# Coherence of the actual current-band particular potential

The common copy coefficient is retained, including its cutoffs.  Its vector
potential is transported before taking the physical curl.  The derivative
identity uses an invertible linear chart and does not require an additional
smoothness assumption on the phase.
-/

noncomputable section

namespace NavierStokes.ActualParticularPotentialCoherence

open Set Function Filter HarmonicCalculus PhysicalParticularWave
open CorrectionInitialization CorrectionInitialization.ActualPrimary
open scoped Topology ContDiff


section ExactCalculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The phase scale cancels the inverse carrier in the literal potential.
An invertible chart also handles the convention for a nonexistent derivative. -/
theorem vectorPotential_equiv (e : E ≃L[ℝ] F) {s b K L}
    (hs : s ≠ 0) (hb : b ≠ 0) (hK : K ≠ 0) (hKL : K * b = L)
    r R Sr St Sz Vr Vt Vz
    (hr : ∀ x, R (e x) = s * r x)
    (hDr : ∀ x, e (Sr x) = s • Vr (e x))
    (hDt : ∀ x, e (St x) = Vt (e x))
    (hDz : ∀ x, e (Sz x) = s • Vz (e x)) (c : ℝ)
    Φ (a : F → ComplexVector) x :
    CurlClassBounds.vectorPotential K r Sr St Sz
      (fun y => b * Φ (e y)) (fun y => c • a (e y)) x =
      (c / s) • CurlClassBounds.vectorPotential L R Vr Vt Vz Φ a (e x) := by
  ext i
  simp only [CurlClassBounds.vectorPotential, vectorMode, mode, CurlClassBounds.coefficient,
    (ActualPrimaryCoherence.phaseNormal_equiv e hs r R Sr St Sz Vr Vt Vz
        hr hDr hDt hDz b Φ x), PhysicalCurlCovariance.normalCoefficient_scale _ _ (mul_ne_zero hb hs) c,
    (PhysicalCurlCovariance.carrier_eq_of_products (by rw [← mul_assoc, hKL]) : carrier K (fun y => b * Φ (e y)) x = carrier L Φ (e x)), Pi.smul_apply, real_smul, smul_eq_mul]
  rw [← mul_assoc (CurlClassBounds.inverseCarrier K), (show CurlClassBounds.inverseCarrier K * ((c / (b * s) : ℝ) : ℂ) =
      ((c / s : ℝ) : ℂ) * CurlClassBounds.inverseCarrier L by
      rw [← hKL]
      unfold CurlClassBounds.inverseCarrier
      push_cast
      field_simp [ofReal_ne_zero.2 hK, ofReal_ne_zero.2 hb,
        ofReal_ne_zero.2 hs])]
  ring

end ExactCalculus

/-- The physical potential has the scale exponent `h`, one half below the
velocity exponent. -/
theorem potential_weight {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) h :
    velocityWeight h Q Qr / ratioPower Q Qr (1 / 2) = ratioPower Q Qr h := by
  rw [velocityWeight, ratioPower_div hQ hQr]
  congr 1
  unfold CoordinateAlgebra.A
  ring

variable {B N0 : ℕ}

abbrev Label := ActualParticularStageControls.Label

/-- The potential of the actual current common coefficient. -/
noncomputable def potential (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) : WaveSpace → ComplexVector :=
  (ActualReferenceRebase.actualCoefficients x l j).curlPotential
    (CorrectionStep.ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
    (ActualParticularStageControls.directions (B := B)) n

/-- The complete harmonic pressure, with the actual current common pressure
coefficient and the same carrier. -/
noncomputable def pressureMode (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) : WaveSpace → ℂ :=
  mode ((ActualReferenceRebase.actualCoefficients x l j).frequency n)
    ((ActualReferenceRebase.actualCoefficients x l j).phase n)
    ((ActualReferenceRebase.actualCoefficients x l j).pressure n)

theorem potential_eq_copyData x
    (l : Label B N0) j n :
    potential x l j n = (ActualParticularCoherence.copyData x l j).common.curlPotential
      (CorrectionStep.ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
      (ActualParticularStageControls.directions (B := B)) n := rfl

theorem pressureMode_eq_copyData x
    (l : Label B N0) j n :
    pressureMode x l j n = mode ((ActualParticularCoherence.copyData x l j).background.frequency n)
      ((ActualParticularCoherence.copyData x l j).background.phase n)
      ((ActualParticularCoherence.copyData x l j).common.pressure n) := rfl

theorem potential_eq x
    (l : Label B N0) j n :
    potential x l j n = CurlClassBounds.vectorPotential
      ((j : ℝ) * (x.coefficients.blocks l).frequency n) (fun y : WaveSpace => y.1.1.1)
      ((ActualParticularStageControls.directions (B := B)).radialField n)
      (fun _ => (ActualParticularStageControls.directions (B := B)).angular)
      ((ActualParticularStageControls.directions (B := B)).axialField
        (CorrectionStep.ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip) n)
      ((ActualReferenceRebase.actualCoefficients x l j).phase n)
      ((ActualReferenceRebase.actualCoefficients x l j).amplitude n) := rfl

theorem pressureMode_eq x
    (l : Label B N0) j n :
    pressureMode x l j n = mode ((j : ℝ) * (x.coefficients.blocks l).frequency n)
      ((ActualReferenceRebase.actualCoefficients x l j).phase n)
      ((ActualReferenceRebase.actualCoefficients x l j).pressure n) := rfl

/-- Current-copy potential covariance is a consequence of actual source
continuity, support/order, and incoming state/block coherence. -/
theorem potential_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (I : ActualParticularCoherence.SourceInputs x l)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier h n)
    {V : Set TorusInverse.Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    n m k (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hmap : MapsTo (GaugeStateCoherence.bandSlowEquiv h n m) V standardRegion.carrier)
    (HS : ActualReferenceRebase.StateComparison x V n m k)
    (HB : ActualReferenceRebase.BlockComparison x l V n m k)
    j (hj : j ≠ 0) z (hz : z ∈ ActualParticularCoherence.waveDomain V) :
    potential x l j n z = ratioPower (ChartScales.Q n) (ChartScales.Q m) h •
      potential x l j m (ActualParticularCoherence.bandMap n m z) := by
  have hf (a : ℕ) : (x.coefficients.blocks l).frequency a ≠ 0 := by
    rw [hfrequency]
    exact (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h a)).ne'
  apply (fun x
      l (j : ℤ) (n m : ℕ)
      (hKn : (j : ℝ) * (x.coefficients.blocks l).frequency n ≠ 0)
      (hKm : (j : ℝ) * (x.coefficients.blocks l).frequency m ≠ 0) z
      ha
      (hp : (ActualReferenceRebase.actualCoefficients x l j).phase n =ᶠ[𝓝 z]
        fun y => (((j : ℝ) * (x.coefficients.blocks l).frequency m) /
          ((j : ℝ) * (x.coefficients.blocks l).frequency n)) *
            (ActualReferenceRebase.actualCoefficients x l j).phase m
              (ActualParticularCoherence.bandMap n m y)) ↦ show potential x l j n z = ratioPower (ChartScales.Q n) (ChartScales.Q m) h •
        potential x l j m (ActualParticularCoherence.bandMap n m z) by
      let d := ActualParticularStageControls.directions (B := B)
      let s := CorrectionStep.ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip
      rw [potential_eq, potential_eq]
      rw [PhysicalCurlCovariance.vectorPotential_congr
        ((j : ℝ) * (x.coefficients.blocks l).frequency n) (fun y => y.1.1.1)
        (d.radialField n) (fun _ => d.angular) (d.axialField s n)
        (b := fun y => velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
          (ActualReferenceRebase.actualCoefficients x l j).amplitude m
            (ActualParticularCoherence.bandMap n m y)) hp ha]
      simpa only [potential_weight (ChartScales.Q_pos n) (ChartScales.Q_pos m)] using (vectorPotential_equiv (ActualParticularCoherence.bandMap n m)
          (L := (j : ℝ) * (x.coefficients.blocks l).frequency m)
          (ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _).ne'
          (div_ne_zero hKm hKn) hKn (by field_simp [hKn, (mul_ne_zero_iff.1 hKn).2])
          (·.1.1.1) (·.1.1.1)
          (d.radialField n) (fun _ => d.angular) (d.axialField s n)
          (d.radialField m) (fun _ => d.angular) (d.axialField s m)
          (ActualParticularCoherence.bandMap_radius n m)
          (ActualParticularCoherence.bandMap_radial B n m)
          (ActualParticularCoherence.bandMap_angular B n m)
          (ActualParticularCoherence.bandMap_axial B n m)
          (velocityWeight h (ChartScales.Q n) (ChartScales.Q m))
          ((ActualReferenceRebase.actualCoefficients x l j).phase m)
          ((ActualReferenceRebase.actualCoefficients x l j).amplitude m) z)) x l j n m
    (mul_ne_zero (by exact_mod_cast hj) (hf n))
    (mul_ne_zero (by exact_mod_cast hj) (hf m)) z
  · exact (ActualParticularCoherence.raw_outputs x l I hfrequency hV htime n m k hi HS HB
      j hj z hz (by rw [ActualParticularCoherence.parameterChange_slow]; exact hmap hz)).1
  · filter_upwards [(ActualParticularCoherence.waveDomain_open hV).mem_nhds hz] with y hy
    exact ActualParticularCoherence.phase_band x l n m k hi HB j hj (hf n) (hf m) y hy

/-- The full current harmonic pressure has the square velocity scale. -/
theorem pressureMode_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (I : ActualParticularCoherence.SourceInputs x l)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier h n)
    {V : Set TorusInverse.Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    n m k (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hmap : MapsTo (GaugeStateCoherence.bandSlowEquiv h n m) V standardRegion.carrier)
    (HS : ActualReferenceRebase.StateComparison x V n m k)
    (HB : ActualReferenceRebase.BlockComparison x l V n m k)
    j (hj : j ≠ 0) z (hz : z ∈ ActualParticularCoherence.waveDomain V) :
    pressureMode x l j n z = pressureWeight h (ChartScales.Q n) (ChartScales.Q m) •
      pressureMode x l j m (ActualParticularCoherence.bandMap n m z) := by
  have hf (a : ℕ) : (x.coefficients.blocks l).frequency a ≠ 0 := by
    rw [hfrequency]
    exact (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h a)).ne'
  apply (fun x
      l (j : ℤ) (n m : ℕ)
      (hKn : (j : ℝ) * (x.coefficients.blocks l).frequency n ≠ 0) z
      (ha : (ActualReferenceRebase.actualCoefficients x l j).pressure n z =
        pressureWeight h (ChartScales.Q n) (ChartScales.Q m) •
          (ActualReferenceRebase.actualCoefficients x l j).pressure m
            (ActualParticularCoherence.bandMap n m z))
      (hp : (ActualReferenceRebase.actualCoefficients x l j).phase n z =
        (((j : ℝ) * (x.coefficients.blocks l).frequency m) /
          ((j : ℝ) * (x.coefficients.blocks l).frequency n)) *
            (ActualReferenceRebase.actualCoefficients x l j).phase m
              (ActualParticularCoherence.bandMap n m z)) ↦ show pressureMode x l j n z = pressureWeight h (ChartScales.Q n) (ChartScales.Q m) •
        pressureMode x l j m (ActualParticularCoherence.bandMap n m z) by
      rw [pressureMode_eq, pressureMode_eq]
      simp [mode, ha, (PhysicalCurlCovariance.carrier_eq_of_products (by
          rw [hp, ← mul_assoc, mul_div_cancel₀ _ hKn]) : carrier ((j : ℝ) * (x.coefficients.blocks l).frequency n)
          ((ActualReferenceRebase.actualCoefficients x l j).phase n) z =
          carrier ((j : ℝ) * (x.coefficients.blocks l).frequency m)
            ((ActualReferenceRebase.actualCoefficients x l j).phase m)
            (ActualParticularCoherence.bandMap n m z)), real_smul, mul_assoc]) x l j n m (mul_ne_zero (by exact_mod_cast hj) (hf n)) z
  · exact (ActualParticularCoherence.raw_outputs x l I hfrequency hV htime n m k hi HS HB
      j hj z hz (by rw [ActualParticularCoherence.parameterChange_slow]; exact hmap hz)).2.1
  · grind [ActualParticularCoherence.phase_band]

end NavierStokes.ActualParticularPotentialCoherence
