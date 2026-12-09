module

public import NavierStokes.HarmonicFields
public import NavierStokes.CopySolveCompatibility
public import NavierStokes.LinearWaveBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Complex

@[expose] public section

/-!
# Angular invariance of constructed stripped copy and curl coefficients

Only primitive translation identities are assumed. The actual copy solve,
its pressure, and the stripped cylindrical curl inherit those identities.
The oscillatory carrier retains its separate angular character.
-/

noncomputable section

namespace NavierStokes.CopyAngularInvariance

open Set Function Filter
open scoped ContDiff Topology BigOperators InnerProductSpace
open CommonCoverSolve TorusInverse

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

noncomputable def Invariant (θ : D) {E : Type} (f : D → E) : Prop :=
  ∀ (x : D) (t : ℝ), f (x + t • θ) = f x

noncomputable def AffinePhase (θ : D) (m : ℝ) (Φ : D → ℝ) : Prop :=
  ∀ (x : D) (t : ℝ), Φ (x + t • θ) = Φ x + m * t

namespace Invariant

variable {θ : D} {E F G : Type} {f : D → E} {g : D → F}

theorem const (e : E) : Invariant θ (fun _ => e) := fun _ _ => rfl

theorem map (hf : Invariant θ f) (T : E → F) : Invariant θ (fun x => T (f x)) := by
  intro x t
  exact congrArg T (hf x t)

theorem map₂ (hf : Invariant θ f) (hg : Invariant θ g) (T : E → F → G) :
    Invariant θ (fun x => T (f x) (g x)) := by
  intro x t
  exact congrArg₂ T (hf x t) (hg x t)

theorem component {ι : Type} {F : ι → Type} {f : D → ∀ i, F i}
    (hf : Invariant θ f) i : Invariant θ (f · i) := hf.map (· i)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem tsum_invariant {ι : Type} {f : ι → D → E} (hf : ∀ i, Invariant θ (f i)) :
    Invariant θ (∑' i, f i ·) := by
  intro x t
  apply tsum_congr
  intro i
  exact hf i x t

/-- Translation covariance of the actual Fréchet derivative, including its
canonical zero value when the original function is not differentiable. -/
theorem fderiv_invariant (hf : Invariant θ f) : Invariant θ (fderiv ℝ f) := by
  intro x t
  rw [← fderiv_comp_add_right (t • θ), (funext (hf · t) : (fun y => f (y + t • θ)) = f)]

theorem along {V} (hf : Invariant θ f) (hV : Invariant θ V) :
    Invariant θ (HarmonicCalculus.along V f) := by
  intro x t
  simp [HarmonicCalculus.along, hf.fderiv_invariant x t, hV x t]

theorem directional_zero (hf : Invariant θ f) x : fderiv ℝ f x θ = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hA : HasDerivAt (fun t : ℝ => f (x + t • θ)) (fderiv ℝ f x θ) 0 := by
      apply hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      · simpa [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add x)
      · simp
    rw [(funext (hf x) : (fun t => f (x + t • θ)) = fun _ => f x)] at hA
    exact hA.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply]

theorem along_zero (hf : Invariant θ f) x :
    HarmonicCalculus.along (fun _ => θ) f x = 0 := hf.directional_zero x

end Invariant

namespace AffinePhase

variable {θ : D} {m : ℝ} {Φ : D → ℝ}

theorem fderiv_invariant (hΦ : AffinePhase θ m Φ) : Invariant θ (fderiv ℝ Φ) := by
  intro x t
  rw [← fderiv_comp_add_right (t • θ), (funext (hΦ · t) : (fun y => Φ (y + t • θ)) = fun y => Φ y + m * t), fderiv_add_const]

theorem along_invariant (hΦ : AffinePhase θ m Φ) {V} (hV : Invariant θ V) :
    Invariant θ (HarmonicCalculus.along V Φ) := by
  intro x t
  simp [HarmonicCalculus.along, hΦ.fderiv_invariant x t, hV x t]

theorem directional_eq (hΦ : AffinePhase θ m Φ) {x} (hd : DifferentiableAt ℝ Φ x) :
    fderiv ℝ Φ x θ = m := by
  have hA : HasDerivAt (fun t : ℝ => Φ (x + t • θ)) (fderiv ℝ Φ x θ) 0 := by
    apply hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    · simpa [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add x)
    · simp
  rw [(funext (hΦ x) : (fun t => Φ (x + t • θ)) = fun t => Φ x + m * t)] at hA
  exact hA.unique (show HasDerivAt (fun t => Φ x + m * t) m 0 by simpa [mul_one, id_eq] using ((hasDerivAt_id (0 : ℝ)).const_mul m).const_add (Φ x))

end AffinePhase

/-! ## Actual copy solves under angular translation of the slow parameter -/

section CopySolve

variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

theorem slow_shift_apply {F} {f : P × Plane → F} {θ}
    (hf : Invariant (θ, (0 : Plane)) f) p Y (t : ℝ) :
    f (p + t • θ, Y) = f (p, Y) := by
  simpa using hf (p, Y) t

theorem anchoredSolve_invariant (d : LinearData P V E) g (hab : a ≤ b)
    θ (hA : Invariant (θ, (0 : Plane)) d.coefficient)
    (hB : Invariant (θ, (0 : Plane)) d.forcingMap)
    (hf : Invariant (θ, (0 : Plane)) d.source) j s :
    Invariant (θ, (0 : Plane)) (d.anchoredSolve g hab j · s) := by
  rintro ⟨p, Y⟩ t
  change d.anchoredSolve g hab j (p + t • θ, Y + t • (0 : Plane)) s = _
  rw [smul_zero, add_zero]
  simp [LinearData.anchoredSolve, (show d.coefficientPath (a := a) (b := b) g j (p + t • θ, Y) =
      d.coefficientPath g j (p, Y) by
      apply CopySolveCompatibility.pathFamily_congr
      intro u
      exact slow_shift_apply hA p _ t), (show d.forcingPath (a := a) (b := b) g j (p + t • θ, Y) =
      d.forcingPath g j (p, Y) by
      apply CopySolveCompatibility.pathFamily_congr
      intro u
      simp [LinearData.forcingAlong, slow_shift_apply hB, slow_shift_apply hf])]

theorem copySolve_invariant (d : LinearData P V E) g (hab : a ≤ b)
    θ (hA : Invariant (θ, (0 : Plane)) d.coefficient)
    (hB : Invariant (θ, (0 : Plane)) d.forcingMap)
    (hf : Invariant (θ, (0 : Plane)) d.source) j :
    Invariant (θ, (0 : Plane)) (d.copySolve g hab j) := by
  rintro ⟨p, Y⟩ t
  change d.copySolve g hab j (p + t • θ, Y + t • (0 : Plane)) = _
  rw [smul_zero, add_zero]
  unfold LinearData.copySolve
  exact slow_shift_apply (anchoredSolve_invariant d g hab θ hA hB hf j _) p Y t

end CopySolve

/-! ## Tangent data and the actual pressure formula -/

section Tangent

variable {P H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ}

structure TangentInvariant (θ : P) (d : TangentData P H) : Prop where
  normal : Invariant (θ, (0 : Plane)) d.normal
  normalDot : Invariant (θ, (0 : Plane)) d.normalDot
  action : Invariant (θ, (0 : Plane)) d.action
  damping : Invariant (θ, (0 : Plane)) d.damping
  source : Invariant (θ, (0 : Plane)) d.source

omit [CompleteSpace H] in
theorem TangentInvariant.coefficient {θ} {d : TangentData P H} (h : TangentInvariant θ d) :
    Invariant (θ, (0 : Plane)) d.linearData.coefficient := by
  intro x t
  simp only [TangentData.linearData, h.normal x t, h.normalDot x t, h.action x t, h.damping x t]

omit [CompleteSpace H] in
theorem TangentInvariant.forcingMap {θ} {d : TangentData P H} (h : TangentInvariant θ d) :
    Invariant (θ, (0 : Plane)) d.linearData.forcingMap := by
  intro x t
  simp only [TangentData.linearData, h.normal x t]

theorem TangentInvariant.copySolve_invariant {θ} {d : TangentData P H} (h : TangentInvariant θ d)
    g (hab : a ≤ b) j :
    Invariant (θ, (0 : Plane)) (d.linearData.copySolve g hab j) :=
  CopyAngularInvariance.copySolve_invariant d.linearData g hab θ
    h.coefficient h.forcingMap h.source j

noncomputable def copyNativePoint (g : Geometry) (j : Frequency) (x : P × Plane) : P × Plane :=
  (x.1, g.coordinates j x.2)

theorem native_invariant {F} {θ} {f : P × Plane → F}
    (hf : Invariant (θ, (0 : Plane)) f) g j :
    Invariant (θ, (0 : Plane)) (fun x => f (copyNativePoint g j x)) := by
  rintro ⟨p, Y⟩ t
  change f (copyNativePoint g j (p + t • θ, Y + t • (0 : Plane))) = _
  rw [smul_zero, add_zero]
  unfold copyNativePoint
  exact slow_shift_apply hf p _ t

/-- Same scalar formula as the particular-wave pressure, evaluated on the
constructed copy solve and the actual source at the current common point. -/
noncomputable def copyPressureReal (d : TangentData P H) (g : Geometry) (hab : a ≤ b)
    (j : Frequency) (x : P × Plane) : ℝ :=
  TangentProjection.pressureCoefficient (d.normal (copyNativePoint g j x))
    (d.normalDot (copyNativePoint g j x)) (d.linearData.copySolve g hab j x)
    (d.action (copyNativePoint g j x) (d.linearData.copySolve g hab j x)) (d.source x)

noncomputable def copyPressure (d : TangentData P H) (g : Geometry) (hab : a ≤ b)
    (j : Frequency) (K : ℝ) (x : P × Plane) : ℂ :=
  I * (copyPressureReal d g hab j x : ℂ) / (K : ℂ)

theorem TangentInvariant.copyPressureReal_invariant {θ} {d : TangentData P H}
    (h : TangentInvariant θ d) g (hab : a ≤ b) j :
    Invariant (θ, (0 : Plane)) (copyPressureReal d g hab j) := by
  intro x t
  simp only [copyPressureReal, native_invariant h.normal g j x t,
    native_invariant h.normalDot g j x t, native_invariant h.action g j x t,
    h.copySolve_invariant g hab j x t, h.source x t]

theorem TangentInvariant.copyPressure_invariant {θ} {d : TangentData P H}
    (h : TangentInvariant θ d) g (hab : a ≤ b) j K :
    Invariant (θ, (0 : Plane)) (copyPressure d g hab j K) :=
  (h.copyPressureReal_invariant g hab j).map (fun r => I * (r : ℂ) / (K : ℂ))

theorem nativeCutoff_invariant (θ : P) (g : Geometry) (κ : Plane → ℝ) j :
    Invariant (θ, (0 : Plane)) (fun x => κ (g.coordinates j x.2)) := (show Invariant (θ, (0 : Plane)) (fun x : P × Plane => x.2) by
      intro x t
      change x.2 + t • (0 : Plane) = x.2
      simp).map (fun Y => κ (g.coordinates j Y))

end Tangent

/-! ## Invariance of the actual stripped cylindrical curl -/

section Curl

variable {θ : D} {R : D → ℝ} {Vr Vθ Vz : D → D} {Φ : D → ℝ} {m : ℝ}
  {a : D → CurlClassBounds.ComplexVector}

theorem phaseNormal_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hΦ : AffinePhase θ m Φ) :
    Invariant θ (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ) := by
  intro x t
  simp [HarmonicCalculus.phaseNormal, hΦ.along_invariant hr x t,
    hΦ.along_invariant hθ x t, hΦ.along_invariant hz x t, hR x t]

theorem coefficient_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hΦ : AffinePhase θ m Φ) (ha : Invariant θ a) :
    Invariant θ (CurlClassBounds.coefficient R Vr Vθ Vz Φ a) :=
  (phaseNormal_invariant hR hr hθ hz hΦ).map₂ ha CurlClassBounds.normalCoefficient

theorem cylindricalCurl_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (ha : Invariant θ a) : Invariant θ (CurlClassBounds.cylindricalCurl R Vr Vθ Vz a) := by
  intro x t
  simp [CurlClassBounds.cylindricalCurl, hR x t,
    (ha.component 2).along hθ x t, (ha.component 1).along hz x t,
    (ha.component 0).along hz x t, (ha.component 2).along hr x t,
    (ha.component 1).along hr x t, (ha.component 0).along hθ x t, ha x t]

theorem curlRemainder_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (ha : Invariant θ a) K :
    Invariant θ (CurlClassBounds.curlRemainder K R Vr Vθ Vz a) :=
  (cylindricalCurl_invariant hR hr hθ hz ha).map
    (fun v => (1 / K) • (I • v))

theorem realizedCoefficient_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hΦ : AffinePhase θ m Φ) (ha : Invariant θ a) K :
    Invariant θ (CurlClassBounds.realizedCoefficient K R Vr Vθ Vz Φ a) :=
  ha.map₂ (curlRemainder_invariant hR hr hθ hz (coefficient_invariant hR hr hθ hz hΦ ha) K)
    (fun u v => u + v)

end Curl

section ActualCopyCurl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {θ : P} {d : TangentData P CurlClassBounds.RealVector} {a b : ℝ}

end ActualCopyCurl

/-! ## The carrier has its angular character; only the coefficient is invariant -/

section HarmonicPhase

variable {θ : D} {Φ : D → ℝ} {m : ℝ}

theorem mode_translate {a} (ha : Invariant θ a) (hΦ : AffinePhase θ m Φ)
    K x t :
    HarmonicCalculus.mode K Φ a (x + t • θ) =
      exp (HarmonicCalculus.phaseFactor K * ((m * t : ℝ) : ℂ)) *
        HarmonicCalculus.mode K Φ a x := by
  simp [HarmonicCalculus.mode, ha x t, (fun hΦ K x t ↦ show HarmonicCalculus.carrier K Φ (x + t • θ) =
        exp (HarmonicCalculus.phaseFactor K * ((m * t : ℝ) : ℂ)) *
          HarmonicCalculus.carrier K Φ x by
      simp [HarmonicCalculus.carrier, hΦ x t, ofReal_add, mul_add, exp_add]
      ring) hΦ]
  ring

theorem vectorMode_translate {a}
    (ha : Invariant θ a) (hΦ : AffinePhase θ m Φ) K x t :
    HarmonicCalculus.vectorMode K Φ a (x + t • θ) =
      exp (HarmonicCalculus.phaseFactor K * ((m * t : ℝ) : ℂ)) •
        HarmonicCalculus.vectorMode K Φ a x := by
  ext i
  exact mode_translate (ha.component i) hΦ K x t

end HarmonicPhase

section Slice

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem invariant_eq_zeroSlice {f : P × ℝ → E} (hf : Invariant ((0 : P), (1 : ℝ)) f)
    p t : f (p, t) = f (p, 0) := by
  simpa using hf (p, 0) t

theorem affinePhase_eq_zeroSlice {Φ} {m}
    (hΦ : AffinePhase ((0 : P), (1 : ℝ)) m Φ) p t :
    Φ (p, t) = Φ (p, 0) + m * t := by
  simpa using hΦ (p, 0) t

end Slice

/-! ## ExactConditions for the actual corrected coefficient -/

section ExactConditions

open LinearWaveBounds WeightedClasses

variable {s : StripData D} {d : GraphDirections D} {a : WaveCoefficients D}

theorem base_invariant {θ} {R b F G : D → ℝ}
    (hR : Invariant θ R) (hb : Invariant θ b) (hF : Invariant θ F) (hG : Invariant θ G) :
    Invariant θ (LinearWaveResidual.base R b F G) := by
  intro x t
  simp [LinearWaveResidual.base, hR x t, hb x t, hF x t, hG x t]

theorem corrected_amplitude_invariant ψ
    (hR : ∀ n, Invariant d.angular (a.radius n))
    (hr : ∀ n, Invariant d.angular (d.radialField n))
    (hz : ∀ n, Invariant d.angular (d.axialField s n))
    (hΦ : ∀ n, ∃ m, AffinePhase d.angular m (a.phase n))
    (ha : ∀ n, Invariant d.angular (a.amplitude n))
    (hψ : ∀ n, Invariant d.angular (ψ n)) n :
    Invariant d.angular ((a.corrected s d ψ).amplitude n) := by
  obtain ⟨m, hm⟩ := hΦ n
  exact realizedCoefficient_invariant (hR n) (hr n) (Invariant.const _) (hz n) hm
    ((hψ n).map₂ (ha n) (fun r v => r • v)) (a.frequency n)

theorem corrected_pressure_invariant ψ
    (hp : ∀ n, Invariant d.angular (a.pressure n))
    (hψ : ∀ n, Invariant d.angular (ψ n)) n :
    Invariant d.angular ((a.corrected s d ψ).pressure n) :=
  (hψ n).map₂ (hp n) (fun r p => (r : ℂ) * p)

end ExactConditions

end NavierStokes.CopyAngularInvariance
