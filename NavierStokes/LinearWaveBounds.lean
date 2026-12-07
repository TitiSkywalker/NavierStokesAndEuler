module

public import NavierStokes.LinearWaveResidual
public import NavierStokes.CurlClassBounds
public import NavierStokes.GaussianTailFlat
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SizeOf
public import Init.Tactics
public import NavierStokes.WeightedClasses

@[expose] public section

/-!
# Weighted bounds for the actual linear wave remainder

The classes in this file bound `iteratedFDeriv` of the actual stripped
coefficients uniformly in the band.  Radial graph differentiation, axial
rescaling, and the fast direction are kept explicit.
-/

noncomputable section

namespace NavierStokes.LinearWaveBounds

open WeightedClasses HarmonicCalculus Set Filter
open scoped ContDiff Topology BigOperators


variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem class_congr {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    {f g : ℕ → D → E} (hf : MemClass s w α f)
    (he : ∀ n, EqOn (f n) (g n) s.domain) : MemClass s w α g := by
  refine ⟨hf.weight_nonneg, fun n => (hf.smooth n).congr (he n).symm, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n x hx j hj
  have hlocal : f n =ᶠ[𝓝 x] g n := eventually_of_mem (s.isOpen_domain.mem_nhds hx) (he n)
  have hlocal' : f n =ᶠ[𝓝[univ] x] g n := by simpa only [nhdsWithin_univ] using hlocal
  have hjet := hlocal'.iteratedFDerivWithin_eq (𝕜 := ℝ) hlocal.self_of_nhds j
  simp only [iteratedFDerivWithin_univ] at hjet
  rw [← hjet]
  exact hb n x hx j hj

theorem constant_complex_mul {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    {f : ℕ → D → ℂ} (hf : MemClass s w α f) (c : ℂ) :
    MemClass s w α (fun n x => c * f n x) := hf.map ((ContinuousLinearMap.mul ℝ ℂ) c)

theorem band_epsilon (s : StripData D) : BandBound s 1 s.epsilon := by
  simpa only [Real.rpow_one] using bandBound_rpow s 1

/-- Raw direction data. Its numerical and class hypotheses are separate. -/
structure GraphDirections (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  radial : D
  auxiliary : D
  axial : D
  angular : D
  slow : D
  fast : D
  radialScale : ℕ → ℝ
  fastScale : ℕ → ℝ
  radialProfile : D → ℝ

namespace GraphDirections

noncomputable def radialField (d : GraphDirections D) (n : ℕ) (x : D) : D :=
  d.radial + d.radialScale n • (d.radialProfile x • d.auxiliary)

noncomputable def axialField (d : GraphDirections D) (s : StripData D) (n : ℕ) (_ : D) : D :=
  s.epsilon n • d.axial

noncomputable def fastField (d : GraphDirections D) (n : ℕ) (_ : D) : D :=
  d.fastScale n • d.fast

noncomputable def Dfast (d : GraphDirections D) (f : ℕ → D → E) : ℕ → D → E :=
  fun n => along (d.fastField n) (f n)

end GraphDirections

/-- Families of actual phase, base, velocity, and pressure coefficients. -/
structure WaveCoefficients (D : Type*) where
  radius : ℕ → D → ℝ
  radialBase : ℕ → D → ℝ
  frequencyBase : ℕ → D → ℝ
  axialBase : ℕ → D → ℝ
  phase : ℕ → D → ℝ
  amplitude : ℕ → D → ComplexVector
  pressure : ℕ → D → ℂ
  frequency : ℕ → ℝ

namespace WaveCoefficients

noncomputable def normal (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → EuclideanSpace ℝ (Fin 3) :=
  phaseNormal (a.radius n) (d.radialField n) (fun _ => d.angular) (d.axialField s n) (a.phase n)

noncomputable def defect (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ℝ :=
  LinearWaveResidual.materialPhaseDefect (a.radius n) (a.radialBase n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) (fun _ => d.angular) (d.axialField s n)
    (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ => d.slow)) (a.phase n)

noncomputable def remainder (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.remainder (s.epsilon n) (a.frequency n) (a.radius n) (a.radialBase n)
    (a.frequencyBase n) (a.axialBase n) (d.radialField n) (fun _ => d.angular)
    (d.axialField s n) (d.fastField n) (fun _ => d.slow) (a.phase n) (a.amplitude n) (a.pressure n)

noncomputable def principal (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.principal (s.epsilon n) (a.frequency n) (a.radius n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) (fun _ => d.angular) (d.axialField s n) (d.fastField n)
    (a.phase n) (a.amplitude n) (a.pressure n)

noncomputable def principalVelocity (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (f : ℕ → D → ComplexVector) (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.principal (s.epsilon n) (a.frequency n) (a.radius n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) (fun _ => d.angular) (d.axialField s n) (d.fastField n)
    (a.phase n) (f n) (fun _ => 0)

noncomputable def addAmplitude (a : WaveCoefficients D) (f : ℕ → D → ComplexVector) :
    WaveCoefficients D := {a with amplitude := fun n x => a.amplitude n x + f n x}

noncomputable def withCutoff (a : WaveCoefficients D) (ψ : ℕ → D → ℝ) : WaveCoefficients D :=
  { a with
    amplitude := fun n x => ψ n x • a.amplitude n x
    pressure := fun n x => (ψ n x : ℂ) * a.pressure n x }

/-- The retained coefficient after cutoff and exact-curl correction.
The two slot tails are not included in this definition. -/
noncomputable def goodCoefficient (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (ψ : ℕ → D → ℝ) (f : ℕ → D → ComplexVector)
    (n : ℕ) (x : D) : ComplexVector :=
  a.principalVelocity s d f n x + ((a.withCutoff ψ).addAmplitude f).remainder s d n x

noncomputable def harmonicResidual (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.linearResidual (s.epsilon n) (a.radius n) (d.radialField n) (fun _ => d.angular)
    (d.axialField s n) (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ => d.slow))
    (LinearWaveResidual.complexBase (a.radius n) (a.radialBase n) (a.frequencyBase n) (a.axialBase n))
    (vectorMode (a.frequency n) (a.phase n) (a.amplitude n))
    (mode (a.frequency n) (a.phase n) (a.pressure n))

end WaveCoefficients

namespace WaveCoefficients

/-- The actual coefficient error from taking the curl of the normalized
harmonic vector potential. -/
noncomputable def curlCorrection (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (n : ℕ) : D → ComplexVector :=
  CurlClassBounds.curlRemainder (a.frequency n) (a.radius n) (d.radialField n)
    (fun _ => d.angular) (d.axialField s n)
    (CurlClassBounds.coefficient (a.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n) (a.phase n) (a.amplitude n))

noncomputable def curlPotential (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (n : ℕ) : D → ComplexVector :=
  CurlClassBounds.vectorPotential (a.frequency n) (a.radius n) (d.radialField n)
    (fun _ => d.angular) (d.axialField s n) (a.phase n) (a.amplitude n)

noncomputable def corrected (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (ψ : ℕ → D → ℝ) : WaveCoefficients D :=
  (a.withCutoff ψ).addAmplitude ((a.withCutoff ψ).curlCorrection s d)

noncomputable def constructedGood (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (ψ : ℕ → D → ℝ) : ℕ → D → ComplexVector :=
  a.goodCoefficient s d ψ ((a.withCutoff ψ).curlCorrection s d)

end WaveCoefficients

/-- Only primitive coefficient classes and scale bounds are inputs.
No remainder or residual bound occurs in this structure. -/
structure InputBounds (s : StripData D) (P : ℕ → D → ℝ) (α κ : ℝ)
    (d : GraphDirections D) (a : WaveCoefficients D) : Prop where
  loss_nonneg : 0 ≤ κ
  zeta_le_one : ∀ x ∈ s.domain, s.zeta x ≤ 1
  radial_profile : UnweightedClass s 0 (fun _ => d.radialProfile)
  radial_scale : BandBound s (-κ) d.radialScale
  fast_scale : BandBound s 0 d.fastScale
  frequency_scale : BandBound s (-(1 / 2 : ℝ)) a.frequency
  radius : UnweightedClass s 0 a.radius
  inverse_radius : UnweightedClass s 0 (fun n x => (a.radius n x)⁻¹)
  radial_base : UnweightedClass s 1 a.radialBase
  frequency_base : UnweightedClass s 0 a.frequencyBase
  axial_base : UnweightedClass s 0 a.axialBase
  radial_base_aux : ∀ n x, x ∈ s.domain → fderiv ℝ (a.radialBase n) x d.auxiliary = 0
  frequency_base_aux : ∀ n x, x ∈ s.domain → fderiv ℝ (a.frequencyBase n) x d.auxiliary = 0
  axial_base_aux : ∀ n x, x ∈ s.domain → fderiv ℝ (a.axialBase n) x d.auxiliary = 0
  normal : ∀ i, UnweightedClass s 0 (fun n x => a.normal s d n x i)
  defect : UnweightedClass s 1 (a.defect s d)
  amplitude : ∀ i, WaveClass s P α (fun n x => a.amplitude n x i)
  pressure : WaveClass s P (α + 1 / 2) a.pressure

noncomputable def insertComponent (i : Fin 3) : ℂ →L[ℝ] ComplexVector :=
  ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.id ℝ ℂ else 0

namespace InputBounds

variable {s : StripData D} {P : ℕ → D → ℝ} {α κ : ℝ}
  {d : GraphDirections D} {a : WaveCoefficients D}

end InputBounds

/-- These hypotheses are the actual local geometric and angular conditions
needed to apply the exact differential identity. -/
structure ExactConditions (s : StripData D) (d : GraphDirections D) (a : WaveCoefficients D) : Prop where
  phase_smooth : ∀ n, ContDiffOn ℝ ∞ (a.phase n) s.domain
  radius_nonzero : ∀ n x, x ∈ s.domain → a.radius n x ≠ 0
  radial_radius : ∀ n x, x ∈ s.domain → along (d.radialField n) (a.radius n) x = 1
  base_angular : ∀ n x, x ∈ s.domain → ∀ i,
    along (fun _ => d.angular) (fun y =>
      LinearWaveResidual.base (a.radius n) (a.radialBase n) (a.frequencyBase n) (a.axialBase n) y i) x = 0
  amplitude_angular : ∀ n i, EqOn
    (along (fun _ => d.angular) (fun y => a.amplitude n y i)) (fun _ => 0) s.domain
  phase_angular : ∀ n, ∃ p : ℝ, EqOn (along (fun _ => d.angular) (a.phase n)) (fun _ => p) s.domain
  pressure_angular : ∀ n x, x ∈ s.domain → along (fun _ => d.angular) (a.pressure n) x = 0

/-- The two excluded slot terms remain explicit fields. Their Gaussian
flatness is a separate analytic theorem, never an instruction to set them to zero. -/
noncomputable def excludedSlotError (d : GraphDirections D) (ψ : ℕ → D → ℝ)
    (a source : ℕ → D → ComplexVector) : ℕ → D → ComplexVector := fun n x =>
  d.Dfast ψ n x • a n x + (1 - ψ n x) • source n x

end NavierStokes.LinearWaveBounds
