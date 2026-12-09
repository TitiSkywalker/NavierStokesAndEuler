module

public import NavierStokes.LocalizedWaveBounds
public import NavierStokes.ParticularCopyBounds
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# Curl realization on native phase patches

The geometric and tangency hypotheses are imposed only where the raw
wave is used. The cutoff coefficient has a zero germ elsewhere in its
copy cell. The actual common potential and corrected wave inherit the
local curl and divergence identities through those germs.
-/

noncomputable section

namespace NavierStokes.LocalizedCurlRealization

open Set Function Filter WeightedClasses HarmonicCalculus LinearWaveBounds
open PeriodizedWaveBounds CurlClassBounds
open scoped Topology ContDiff InnerProductSpace


variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem geometry_restrict {U V} {R} {Vr Vθ Vz : D → D}
    (G : CylindricalGeometry U R Vr Vθ Vz) (hV : IsOpen V) (hVU : V ⊆ U) :
    CylindricalGeometry V R Vr Vθ Vz :=
  { isOpen := hV
    radius_smooth := G.radius_smooth.mono hVU
    radius_ne := fun x hx => G.radius_ne x (hVU hx)
    radial_smooth := G.radial_smooth.mono hVU
    angular_smooth := G.angular_smooth.mono hVU
    axial_smooth := G.axial_smooth.mono hVU
    radial_radius := fun x hx => G.radial_radius x (hVU hx)
    angular_radius := fun x hx => G.angular_radius x (hVU hx)
    axial_radius := fun x hx => G.axial_radius x (hVU hx)
    radial_angular := fun x hx => G.radial_angular x (hVU hx)
    radial_axial := fun x hx => G.radial_axial x (hVU hx)
    angular_axial := fun x hx => G.angular_axial x (hVU hx) }

theorem normalDot_real_smul (N : ProblemStatement.Space) (r : ℝ)
    a :
    normalDot N (r • a) = (r : ℂ) * normalDot N a := by grind [normalDot, Pi.smul_apply, Complex.real_smul]

/-- Primitive smoothness, cylindrical geometry, and raw tangency on the
genuine native phase patch. No corrected-wave equation is an input. -/
structure RawData (a : CopyData D I) (s : StripData D) (d : GraphDirections D)
    (C : ℕ → I → Set D) : Prop where
  geometry : ∀ n i, CylindricalGeometry (s.domain ∩ C n i) (a.background.radius n)
    (d.radialField n) (fun _ => d.angular) (d.axialField s n)
  phase : ∀ n i, ContDiffOn ℝ ∞ (a.background.phase n) (s.domain ∩ C n i)
  amplitude : ∀ n i, ContDiffOn ℝ ∞ (a.amplitude n i) (s.domain ∩ C n i)
  cutoff : ∀ n i, ContDiffOn ℝ ∞ (a.cutoff n i) (s.domain ∩ C n i)
  frequency : ∀ n, a.background.frequency n ≠ 0
  normal : ∀ n i x, x ∈ s.domain ∩ C n i → a.background.normal s d n x ≠ 0
  tangent : ∀ n i x, x ∈ s.domain ∩ C n i →
    normalDot (a.background.normal s d n x) (a.amplitude n i x) = 0

namespace RawData

variable {a : CopyData D I} {s : StripData D} {d : GraphDirections D}
  {C : ℕ → I → Set D}

variable (h : RawData a s d C)

include h

end RawData

/-- The whole native corrected field and its potential vanish as germs
whenever the cutoff amplitude does. No background regularity is needed. -/
theorem native_zero_germs (a : CopyData D I) s d
    {n} {i} {x}
    (ha : (a.localized i).amplitude n =ᶠ[𝓝 x] fun _ => 0) :
    ((a.localized i).curlPotential s d n =ᶠ[𝓝 x] fun _ => 0) ∧
    ((a.corrected s d i).amplitude n =ᶠ[𝓝 x] fun _ => 0) ∧
    (vectorMode (a.background.frequency n) (a.background.phase n)
      ((a.corrected s d i).amplitude n) =ᶠ[𝓝 x] fun _ => 0) := by
  have hp := potential_germ ha (a.background.frequency n) (a.background.radius n)
    (a.background.phase n) (d.radialField n) (fun _ => d.angular) (d.axialField s n)
  have hc := ParticularWaveAssembly.realizedCoefficient_germ ha (a.background.frequency n)
    (a.background.radius n) (d.radialField n) (fun _ => d.angular)
    (d.axialField s n) (a.background.phase n)
  have hA : (a.corrected s d i).amplitude n =ᶠ[𝓝 x] fun _ => 0 := by aesop
  refine ⟨(show (a.localized i).curlPotential s d n =ᶠ[𝓝 x] fun _ => 0 by
      simp [vectorPotential_zero] at hp
      exact hp), hA, ?_⟩
  filter_upwards [hA] with y hy
  ext j
  simp [vectorMode, mode, hy, Pi.zero_apply, zero_mul]

theorem native_identities_of_zero_germ (a : CopyData D I) s
    d {n} {i} {x}
    (ha : (a.localized i).amplitude n =ᶠ[𝓝 x] fun _ => 0) :
    (cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n) ((a.localized i).curlPotential s d n) x =
      vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n) x) ∧
    cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n)) x = 0 := by
  obtain ⟨hA, _, hv⟩ := native_zero_germs a s d ha
  constructor
  · rw [hv.self_of_nhds]
    simpa [cylindricalCurl_zero] using (ParticularWaveAssembly.curl_germ hA (a.background.radius n)
        (d.radialField n) (fun _ => d.angular) (d.axialField s n)).self_of_nhds
  · simpa [cylindricalDivergence_zero] using (divergence_germ hv (a.background.radius n)
      (d.radialField n) (fun _ => d.angular) (d.axialField s n)).self_of_nhds

namespace RawData

variable {a : CopyData D I} {s : StripData D} {d : GraphDirections D}
  {C : ℕ → I → Set D} (h : RawData a s d C)
  (K : Cells D I) (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
  (hcover : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i → x ∈ C n i ∨
    (a.localized i).amplitude n =ᶠ[𝓝 x] fun _ => 0)

include h K hs hcover

end RawData

/-! ## Tangency of the actual raw coefficients -/

section Particular

open CommonCoverSolve TorusInverse ParticularWaveBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : StripData (P × Plane)} {α : ℝ}
  {dirs : GraphDirections (P × Plane)}
  {frame : ℕ → PrimaryODE.FrameData (P × ℝ)}
  {t : ℕ → TangentData P ProblemStatement.Space}
  {source : ℕ → P × Plane → HarmonicCalculus.ComplexVector}
  {harmonic : ℤ} {g : ℕ → Geometry} {L : ℕ → ℝ} {envelope : ℕ → ℝ → ℝ}
  {C : ℕ → Frequency → Set (P × Plane)}

end Particular

end NavierStokes.LocalizedCurlRealization
