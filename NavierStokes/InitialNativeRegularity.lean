module

public import NavierStokes.ActualPrimaryCoherence
public import NavierStokes.ActualPrimaryBounds
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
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

@[expose] public section

/-!
# Full-chart regularity of the initial native copy coefficients

The copied fields use the actual flat radial attachment.  Their regularity
holds across its boundary, rather than only inside the native estimate
domain.  The stripped coefficients are independent of the angular variable.
-/

noncomputable section

namespace NavierStokes.InitialNativeRegularity

open Set Function Filter
open CorrectionInitialization ActualPrimaryBounds
open scoped ContDiff Topology BigOperators

abbrev Point := ActualPrimary.FullPoint
abbrev Frequency := TorusInverse.Frequency

variable {B N0 : ℕ}

/-- The same copied amplitude used by `InitialPhysicalData`. -/
noncomputable def copyAmplitude (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : HarmonicCalculus.ComplexVector :=
  copied (CoordinateAlgebra.A ActualPrimary.h) cutNativeVelocity l n k (nativeOfFull x)

/-- The pressure scaling exponent is twice the velocity exponent. -/
noncomputable def copyPressureCoefficient (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : ℂ :=
  copied (2 * CoordinateAlgebra.A ActualPrimary.h) cutNativePressure l n k (nativeOfFull x)

/-- The actual inverse-carrier potential formed from the copied amplitude. -/
noncomputable def copyPotentialCoefficient (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : HarmonicCalculus.ComplexVector :=
  CurlClassBounds.inverseCarrier ((cutCoefficients l).frequency n) •
    CurlClassBounds.normalCoefficient
      ((cutCoefficients l).normal fullStrip (directions B) n x)
      (copyAmplitude l k n x)

theorem gaussian_smooth (l : SignedLabel B N0) :
    ContDiff ℝ ∞ (ActualPrimary.gaussian l.2) :=
  GaussianTailFlat.profile_contDiff.comp (contDiff_snd.snd.div_const _)

/-- The radial-edge attachment is used before taking the copy. -/
theorem cutNativeVelocity_smooth (l : SignedLabel B N0) :
    ContDiffOn ℝ ∞ (cutNativeVelocity l) WaveEdgeExtension.nativeSlowDomain :=
  (gaussian_smooth l).contDiffOn.smul
    ((ActualPrimary.attachedRawVelocity_smooth B N0 l.1 l.2).continuousLinearMap_comp
      CurlClassBounds.complexify)

theorem cutNativePressure_smooth (l : SignedLabel B N0) :
    ContDiffOn ℝ ∞ (cutNativePressure l) WaveEdgeExtension.nativeSlowDomain :=
  (gaussian_smooth l).contDiffOn.smul (ActualPrimary.attachedRawPressure_smooth B N0 l.1 l.2)

/-- The band cutoff is discrete.  In active bands the copy map preserves
positive native time, and in all other bands the field is identically zero. -/
theorem copied_smooth {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    a (f : SignedLabel B N0 → Native → E)
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) WaveEdgeExtension.nativeSlowDomain)
    l (k : Frequency) n :
    ContDiffOn ℝ ∞ (fun x : Point => copied a f l n k (nativeOfFull x))
      ActualPrimaryCoherence.positiveChart := by
  by_cases hn : near l n
  · simp [copied, ite_eq_left hn]
    exact ((hf l).comp ((copyPoint_smooth l n k).comp nativeOfFull.contDiff).contDiffOn
      ((show MapsTo (fun x => copyPoint l n k (nativeOfFull x))
   ActualPrimaryCoherence.positiveChart WaveEdgeExtension.nativeSlowDomain by
          intro x hx
          change 0 < (ActualSignedGeometry.slowChange ActualPrimary.h (ChartScales.Q n)
            (ChartScales.Q (spatialLabel l).1) (nativeOfFull x).1).2.2
          exact ActualSignedGeometry.slowChange_time (ChartScales.Q_pos n) (ChartScales.Q_pos _) hx))).const_smul _
  · simp [copied, ite_eq_right hn]
    exact contDiffOn_const

theorem cutNormal_eq (l : SignedLabel B N0) n :
    (cutCoefficients l).normal fullStrip (directions B) n =
      (ActualPrimary.chartCoefficients l.1 l.2).normal fullStrip (directions B) n := by aesop

theorem normal_smooth (l : SignedLabel B N0) n :
    ContDiffOn ℝ ∞ ((cutCoefficients l).normal fullStrip (directions B) n)
      ActualPrimaryCoherence.positiveRadialChart := by
  rw [(fun l n ↦ show (cutCoefficients l).normal fullStrip (directions B) n = fun x =>
        ((1 / (ChartScales.carrier ActualPrimary.h n : ℝ)) * Real.sqrt (ChartScales.Q n)) •
          ActualPrimaryCoherence.absoluteNormal l.1 l.2 (ActualPrimaryCoherence.absoluteChart n x) by
      rw [cutNormal_eq]
      funext x
      simpa [ActualPrimary.piece, fullStrip, strip, directions] using
        (ActualPrimaryCoherence.chart_normal_absolute (B := B) (N0 := N0) region l.1 l.2 n x))]
  exact ((ActualPrimaryCoherence.absoluteNormal_smooth l.1 l.2).comp
    (ActualPrimaryCoherence.absoluteChart n).contDiff.contDiffOn (show MapsTo (ActualPrimaryCoherence.absoluteChart n)
      ActualPrimaryCoherence.positiveRadialChart ActualPrimaryCoherence.positiveRadialAbsolute by
        intro x hx
        exact ⟨mul_pos (Real.sqrt_pos.2 (ChartScales.Q_pos n)) hx.1,
          mul_pos (ChartScales.Q_pos n) hx.2⟩)).const_smul _

theorem normal_ne (l : SignedLabel B N0) n {x : Point}
    (hx : x ∈ ActualPrimaryCoherence.positiveRadialChart) :
    (cutCoefficients l).normal fullStrip (directions B) n x ≠ 0 := by
  rw [cutNormal_eq]
  simpa [ActualPrimary.piece, fullStrip, strip, directions] using
    (ActualPrimaryCoherence.piece_normal_ne (B := B) (N0 := N0) region l.1 l.2 n hx)

/-- Joint smoothness includes every radial support boundary at positive
radius and time.  There is no interior-support restriction. -/
theorem copyPotentialCoefficient_smooth (l : SignedLabel B N0) k n :
    ContDiffOn ℝ ∞ (copyPotentialCoefficient l k n)
      ActualPrimaryCoherence.positiveRadialChart := (CurlClassBounds.normalCoefficient_contDiffOn (normal_smooth l n)
    (((copied_smooth _ cutNativeVelocity cutNativeVelocity_smooth l k n : ContDiffOn ℝ ∞ (copyAmplitude l k n) ActualPrimaryCoherence.positiveChart)).mono (fun _ hx => hx.2))
    (fun _ hx => normal_ne l n hx)).const_smul _

theorem copyPressureCoefficient_smooth_radial (l : SignedLabel B N0) k n :
    ContDiffOn ℝ ∞ (copyPressureCoefficient l k n)
      ActualPrimaryCoherence.positiveRadialChart := ((copied_smooth _ cutNativePressure cutNativePressure_smooth l k n : ContDiffOn ℝ ∞ (copyPressureCoefficient l k n) ActualPrimaryCoherence.positiveChart)).mono (fun _ hx => hx.2)

/-- The true phase is affine in angle, so its actual phase normal is
angle-independent even where derivatives are defined by totalization. -/
theorem normal_invariant (l : SignedLabel B N0) n :
    CopyAngularInvariance.Invariant ((0 : LocalSignedRequest.Point), 1)
      ((cutCoefficients l).normal fullStrip (directions B) n) := by
  let h := ActualPrimary.chartCoefficients_angular l.1 l.2
  obtain ⟨m, hm⟩ := h.phase n
  exact CopyAngularInvariance.phaseNormal_invariant (h.radius n)
    (PrimaryResidualClass.directions_radial_invariant (ActualPrimary.commonContext B) n)
    (CopyAngularInvariance.Invariant.const _) (CopyAngularInvariance.Invariant.const _) hm

theorem copyPotentialCoefficient_angle (l : SignedLabel B N0) k n
    x θ :
    copyPotentialCoefficient l k n (x, θ) = copyPotentialCoefficient l k n (x, 0) := CopyAngularInvariance.invariant_eq_zeroSlice ((show CopyAngularInvariance.Invariant ((0 : LocalSignedRequest.Point), 1)
   (copyPotentialCoefficient l k n) by
      exact ((normal_invariant l n).map₂ ((PrimaryResidualClass.invariant_fst (fun y => copied (CoordinateAlgebra.A ActualPrimary.h)
          cutNativeVelocity l n k (ActualSignedGeometry.meanEquiv.symm y)) : CopyAngularInvariance.Invariant ((0 : LocalSignedRequest.Point), 1) (copyAmplitude l k n)))
        CurlClassBounds.normalCoefficient).map
          (fun z => CurlClassBounds.inverseCarrier ((cutCoefficients l).frequency n) • z))) x θ

end NavierStokes.InitialNativeRegularity
