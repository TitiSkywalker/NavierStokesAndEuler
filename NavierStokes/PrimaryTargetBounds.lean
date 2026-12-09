module

public import NavierStokes.LocalSignedRequest
public import NavierStokes.PrimaryGeometryAssembly
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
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
public import NavierStokes.AlignedProfileSpectralCone
public import NavierStokes.BasePhaseGeometry
open Real

@[expose] public section

/-!
# Actual primary covariance and the flat target

The two columns use the two signs of the same representative and the
actual Volterra primary.  Target smallness at the attachment points is
retained as a scalar factor throughout the finite matrix solve.
-/

noncomputable section

open Set Filter Function Matrix
open scoped Topology ContDiff InnerProductSpace BigOperators

namespace NavierStokes.PrimaryTargetBounds
open scoped Topology ContDiff InnerProductSpace BigOperators

abbrev Plane := MovingFrameODE.Plane
abbrev Slow := PhaseCalculus.Slow
abbrev Mat2 := SmoothCovariance.Mat2
abbrev Vec2 := SmoothCovariance.Vec2


noncomputable def phaseSign (j : Fin 2) : ℝ := if j = 0 then 1 else -1

theorem phaseSign_abs j : |phaseSign j| = 1 := by
  fin_cases j <;> norm_num [phaseSign]

/-- The normal and transverse columns in the fixed physical tangent plane. -/
noncomputable def basisMatrix (K : Plane) : Mat2 :=
  fun i j => if j = 0 then MovingFrameODE.quarterTurn K i else K i

noncomputable def modelMatrix (c u : ℝ) (K : Plane) : Mat2 :=
  basisMatrix K * PulseCovariance.signedModel c u

noncomputable def modelNormal (K T : Plane) : ℝ := -⟪T, MovingFrameODE.quarterTurn K⟫_ℝ
noncomputable def modelTransverse (K T : Plane) : ℝ := ⟪T, K⟫_ℝ

theorem modelMatrix_column c u K i j :
    modelMatrix c u K i j =
      c * sqrt (1 + u ^ 2) * MovingFrameODE.quarterTurn K i - phaseSign j * u * K i := by
  fin_cases j <;>
    simp [modelMatrix, basisMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      PulseCovariance.signedModel, PulseCovariance.modelDirection, PulseCovariance.signedSlopes,
      PulseCovariance.radiusProfile, phaseSign] <;> ring

abbrev ModelPoint := ℝ × (Plane × Plane)

noncomputable def modelSet (M u eta : ℝ) : Set ModelPoint :=
  {p | p.1 ∈ Icc (-M) (-(1 / M)) ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧
    eta ≤ modelNormal p.2.1 p.2.2 ∧
    |p.1 * modelTransverse p.2.1 p.2.2| ≤
      (PrimaryRepresentatives.slopeRatio u - eta) * modelNormal p.2.1 p.2.2}

theorem modelNormal_continuous : Continuous (fun p : ModelPoint => modelNormal p.2.1 p.2.2) :=
  ((continuous_snd.snd.inner (MovingFrameODE.quarterTurn.continuous.comp continuous_snd.fst))).neg

noncomputable def modelVector (c s : ℝ) (K : Plane) : Plane :=
  (-s) • K + (c * sqrt (1 + s ^ 2)) • MovingFrameODE.quarterTurn K

theorem modelVector_column c u K j i :
    modelVector c (phaseSign j * u) K i = modelMatrix c u K i j := by grind [phaseSign, modelMatrix_column, modelVector, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem modelVector_lipschitz c s t K (hK : ‖K‖ = 1) :
    ‖modelVector c s K - modelVector c t K‖ ≤ (|c| + 1) * |s - t| := by
  have he : modelVector c s K - modelVector c t K =
      (t-s) • K + (c * (PulseCovariance.radiusProfile s - PulseCovariance.radiusProfile t)) •
        MovingFrameODE.quarterTurn K := by
    unfold modelVector PulseCovariance.radiusProfile
    module
  rw [he]
  calc
    _ ≤ ‖(t-s) • K‖ + ‖(c * (PulseCovariance.radiusProfile s - PulseCovariance.radiusProfile t)) •
        MovingFrameODE.quarterTurn K‖ := norm_add_le _ _
    _ = |s-t| + |c| * |PulseCovariance.radiusProfile s - PulseCovariance.radiusProfile t| := by
      simp [norm_smul, norm_eq_abs, hK, PhaseEstimates.quarterTurn_norm, mul_one, abs_mul,
        abs_sub_comm t s]
    _ ≤ |s-t| + |c| * |s-t| := add_le_add_right
      (mul_le_mul_of_nonneg_left (PulseCovariance.radiusProfile_lipschitz s t) (abs_nonneg c)) _
    _ = _ := by ring

theorem frame_combination_error (k K : Plane) (hk : ‖k‖ = 1) (a b a0 b0 : ℝ) :
    ‖a • k + b • MovingFrameODE.quarterTurn k -
      (a0 • K + b0 • MovingFrameODE.quarterTurn K)‖ ≤
      |a-a0| + |b-b0| + (|a0| + |b0|) * ‖k-K‖ := by
  have he : a • k + b • MovingFrameODE.quarterTurn k -
      (a0 • K + b0 • MovingFrameODE.quarterTurn K) =
      ((a-a0) • k + (b-b0) • MovingFrameODE.quarterTurn k) +
        (a0 • (k-K) + b0 • MovingFrameODE.quarterTurn (k-K)) := by
    rw [map_sub]
    module
  rw [he]
  calc
    _ ≤ ‖(a-a0) • k + (b-b0) • MovingFrameODE.quarterTurn k‖ +
        ‖a0 • (k-K) + b0 • MovingFrameODE.quarterTurn (k-K)‖ := norm_add_le _ _
    _ ≤ (‖(a-a0) • k‖ + ‖(b-b0) • MovingFrameODE.quarterTurn k‖) +
        (‖a0 • (k-K)‖ + ‖b0 • MovingFrameODE.quarterTurn (k-K)‖) :=
      add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ = _ := by
      simp only [norm_smul, norm_eq_abs, PhaseEstimates.quarterTurn_norm, hk, mul_one]
      ring

noncomputable def pulseRatio (d : PrimaryODE.FrameData Slow) (lam u L : ℝ) (p : Slow) (v : ℝ) : Plane :=
  !₂[PrimaryPulseBounds.normalizedPulse d lam u L (p, v/L) 1 /
      PrimaryPulseBounds.normalizedPulse d lam u L (p, v/L) 0,
    PrimaryPulseBounds.normalizedPulse d lam u L (p, v/L) 2 /
      PrimaryPulseBounds.normalizedPulse d lam u L (p, v/L) 0]

noncomputable def geometricRatioConstant (M u : ℝ) : ℝ :=
  (2 * (1 + 3*M) + 4 * (3*M + BasePhaseGeometry.eigenBound M)) *
    BasePhaseGeometry.phaseConstant M / BasePhaseGeometry.normalLower M u

noncomputable def ratioConstant (M u gap : ℝ) : ℝ :=
  geometricRatioConstant M u + 4 * BasePhaseGeometry.eigenBound M *
    GrowingMode.coneConstant gap (BasePhaseGeometry.modalConstant M u)

theorem ratioConstant_nonneg {M u gap} (hM : 1 ≤ M) (hgap : 0 < gap) :
    0 ≤ ratioConstant M u gap := by
  have hg := (fun {M u : ℝ} (hM : 1 ≤ M) ↦ show 0 ≤ geometricRatioConstant M u by
      have hA := (BasePhaseGeometry.normalLower_pos (u := u) hM).le
      have hp := (BasePhaseGeometry.phaseConstant_pos hM).le
      have hM0 : 0 ≤ M := zero_le_one.trans hM
      unfold geometricRatioConstant BasePhaseGeometry.eigenBound
      positivity) (u := u) hM
  have hC := (BasePhaseGeometry.error_constants_nonneg (u := u) hM).2.1
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  unfold ratioConstant GrowingMode.coneConstant BasePhaseGeometry.eigenBound
  positivity

theorem signedSlot_center {u L} (hu : 0 ≤ u) (hL : 0 < L)
    j v :
    |PhaseEstimates.signedSlot (phaseSign j) u L v - phaseSign j * u| =
      u * |v - L / 2| / L := by
  have he : PhaseEstimates.signedSlot (phaseSign j) u L v - phaseSign j * u =
      phaseSign j * u * (v-L/2) / L := by
    unfold PhaseEstimates.signedSlot
    field_simp ; ring
  rw [he, abs_div, abs_mul, abs_mul, phaseSign_abs, one_mul, abs_of_nonneg hu,
    abs_of_pos hL]

section FamilyRatio

open BasePhaseGeometry

variable {ι : Type*} {D : PhaseJetBounds.Domain ι Slow} {h r0 u M : ℝ}
    (a : FamilyData D h r0 u M)
    (hh : 0 ≤ h) (hr : 0 < r0) (hM : 1 ≤ M) (hu : 0 < u) (huM : u ≤ M)
    (hL : 1 / (2 * r0) ≤ M) (hslot : 4 * r0 * ChartScales.Tg ≤ M)
    (hlarge : ∀ i, LargeBand h M u (a.band i))

include hh hr hM hu huM hL hslot hlarge

theorem coefficient_continuous i :
    ContinuousOn ((a.frame i).coefficient 1) (D.carrier i ×ˢ Icc 0 (a.length i)) :=
  ((a.coefficient_jets hh hr hM hu huM hL hslot hlarge 1).smooth i).continuousOn.mono
    (fun _ hz => ⟨hz.1, a.interval_subset_slot hr i hz.2⟩)

theorem primary_ratio_error i {p} (hp : p ∈ D.carrier i)
    {gap} (hgap : 0 < gap)
    (hg : ∀ v ∈ Icc 0 (a.length i),
      gap ≤ ViscousPropagator.referenceEigenvalue (a.lam i) u (a.length i) v)
    (hcone : 2 * GrowingMode.coneConstant gap (modalConstant M u) ≤ D.scale i)
    {v} (hv : v ∈ Icc 0 (a.length i)) :
    ‖pulseRatio (a.frame i) (a.lam i) u (a.length i) p v -
      modelVector (a.c0 i) (a.slope i (p,v)) (a.K i)‖ ≤ ratioConstant M u gap / D.scale i := by
  have hC := a.length_pos hr i
  have hS : 0 < D.scale i := zero_lt_one.trans_le (D.one_le_scale i)
  have hc := a.coefficientControl hh hr hM hu huM hL hslot i (hlarge i) hp
  have hA := coefficient_continuous a hh hr hM hu huM hL hslot hlarge i
  have hQ : a.length i ≤ (2*r0*ChartScales.Tg) * D.scale i := by
    simpa only [FamilyData.length, a.scale_eq i, mul_assoc] using
      (ChartScales.slotLength_bounds r0 h hr.le hh (hlarge i).four_le).2
  have hP (t : ℝ) (_ht : t ∈ Icc 0 (a.length i)) :=
    PrimaryPulseBounds.referenceP_pos (a.lam i) u (a.length i) t
  have hV (t : ℝ) (ht : t ∈ Icc 0 (a.length i)) :
      HasDerivAt (PrimaryPulseBounds.referenceP (a.lam i) u (a.length i))
        (((a.frame i).eigenvalue (p,t) - ViscousPropagator.referenceViscosity (a.lam i) u (a.length i) t) *
          PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) t) t := by
    rw [hc.eigenvalue t ht]
    exact PrimaryPulseBounds.referenceP_hasDerivAt _ _ _ _
  have hE := error_constants_nonneg (u := u) hM
  have hF := PrimaryODE.primary_bounds hC.le (a.frame i)
    (PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) ·.2)
    hA hp hgap hE.2.1 hE.2.2 hS hcone (by simpa using hQ)
    (ViscousPropagator.referenceViscosity (a.lam i) u (a.length i))
    (fun t ht => by rw [hc.eigenvalue t ht]; exact hg t ht)
    hc.errors hc.viscosity hP hV v hv
  have hv' := a.interval_subset_slot hr i hv
  have hJ := (a.phase_estimates hh hr hM (by simpa only [abs_of_pos hu] using huM)
    hL hslot i (hlarge i) hp hv').1
  have hN := a.phase_error_small hh hM i (hlarge i)
  have hB := a.B_pos hh hM i
  have hne := (PhaseEstimates.normal_lower_bounds hB (a.unit i) hN hJ).2.2.1
  have hs := a.slope_bound hr hu.le huM (q := p) hv'
  have hU := reference_profile_bounds (one_div_pos.2 (zero_lt_one.trans_le hM))
    (a.ratio_bound i).1 (a.ratio_bound i).2 (a.magnitude_bound hr hu.le huM hv')
  have hH : |PrimaryODE.referenceProfile (a.c0 i) u (a.length i) v| ≤ eigenBound M :=
    hU.1.trans (by unfold eigenBound; linarith [show 0 ≤ M by linarith])
  have hsq : (a.slope i (p,v))^2 = PulseGrowth.slotMagnitude u (a.length i) v ^ 2 :=
    signedSlot_sq (a.sign i) u (a.length i) v
  have hO : PrimaryODE.referenceProfile (a.c0 i) u (a.length i) v =
      a.c0 i * sqrt (1 + (a.slope i (p,v))^2) := by
    rw [hsq]
    rfl
  rw [(show pulseRatio (a.frame i) (a.lam i) u (a.length i) p v -
      modelVector (a.c0 i) (a.slope i (p,v)) (a.K i) =
      (-MovingFrameODE.radialSlope (a.phase.normal i (p,v))) •
          MovingFrameODE.normalDirection (a.phase.normal i (p,v)) +
        (PrimaryODE.transversePrimary hC.le (a.frame i)
          (PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) ·.2) p v /
          PrimaryODE.radialPrimary hC.le (a.frame i)
            (PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) ·.2) p v) •
          MovingFrameODE.quarterTurn (MovingFrameODE.normalDirection (a.phase.normal i (p,v))) -
        ((-a.slope i (p,v)) • a.K i +
          PrimaryODE.referenceProfile (a.c0 i) u (a.length i) v • MovingFrameODE.quarterTurn (a.K i)) by
      rw [(fun d (lam u : ℝ) {L : ℝ} (hL : 0 < L)
        {U : Set Slow} (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
        {p : Slow} (hp : p ∈ U) {v : ℝ} (hv : v ∈ Icc 0 L)
        (hx : PrimaryODE.radialPrimary hL.le d
          (PrimaryPulseBounds.referenceP lam u L ·.2) p v ≠ 0) ↦ show pulseRatio d lam u L p v =
          (-d.rho (p,v)) • d.frame (p,v) 0 +
            (PrimaryODE.transversePrimary hL.le d (PrimaryPulseBounds.referenceP lam u L ·.2) p v /
              PrimaryODE.radialPrimary hL.le d (PrimaryPulseBounds.referenceP lam u L ·.2) p v) •
                d.frame (p,v) 1 by
          have hLv : L * (v / L) = v := by field_simp
          unfold pulseRatio PrimaryPulseBounds.normalizedPulse
          rw [hLv, PrimaryPulseBounds.fundamental_eq_primary hL U hA hp hv]
          ext i
          fin_cases i <;>
            simp [PrimaryODE.FrameData.ambient, MovingFrameODE.tangent, MovingFrameODE.pack,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PrimaryODE.radialPrimary,
              PrimaryODE.transversePrimary] at * <;>
            field_simp) (a.frame i) (a.lam i) u hC hA hp hv hF.1.ne']
      simp only [FamilyData.frame, PhaseJetBounds.PhaseFamily.frameData, PrimaryODE.FrameData.ofNormalLocal,
        PrimaryODE.localFrame_eq hne, MovingFrameODE.normalFrame_zero, MovingFrameODE.normalFrame_one]
      rw [hO]
      rfl)]
  apply ((fun {n : MovingFrameODE.Space} {K : Plane} {B s delta r h : ℝ}
        (hB : 0 < B) (hK : ‖K‖ = 1) (hd : delta ≤ B / 2)
        (hn : ‖n - MovingFrameODE.pack (B*s) (B • K)‖ ≤ delta) ↦ show ‖(-MovingFrameODE.radialSlope n) • MovingFrameODE.normalDirection n +
            r • MovingFrameODE.quarterTurn (MovingFrameODE.normalDirection n) -
          ((-s) • K + h • MovingFrameODE.quarterTurn K)‖ ≤
            (2 * (1 + |s|) + 4 * (|s| + |h|)) * delta / B + |r-h| by
        have hne := (PhaseEstimates.normal_lower_bounds hB hK hd hn).2.2.1
        have he := frame_combination_error (MovingFrameODE.normalDirection n) K
          (MovingFrameODE.normalDirection_unit hne) (-MovingFrameODE.radialSlope n) r (-s) h
        have hs := PhaseEstimates.radialSlope_close hB hK hd hn
        have hk := PhaseEstimates.normalDirection_close hB hK hd hn
        have hss : |-MovingFrameODE.radialSlope n - -s| = |MovingFrameODE.radialSlope n - s| := by
          rw [← abs_neg]
          congr 1
          ring
        rw [hss, abs_neg] at he
        calc
          _ ≤ |MovingFrameODE.radialSlope n - s| + |r-h| +
              (|s| + |h|) * ‖MovingFrameODE.normalDirection n-K‖ := he
          _ ≤ 2 * (1 + |s|) * delta / B + |r-h| + (|s| + |h|) * (4*delta/B) :=
            add_le_add (add_le_add_left hs _) (mul_le_mul_of_nonneg_left hk (by positivity))
          _ = _ := by ring) hB (a.unit i) hN hJ
      (r := PrimaryODE.transversePrimary hC.le (a.frame i)
        (PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) ·.2) p v /
        PrimaryODE.radialPrimary hC.le (a.frame i)
          (PrimaryPulseBounds.referenceP (a.lam i) u (a.length i) ·.2) p v)
      (h := PrimaryODE.referenceProfile (a.c0 i) u (a.length i) v)).trans
  have hR := (a.B_bounds hh hM i).1
  have hT : 0 ≤ 2*(1+3*M)+4*(3*M+eigenBound M) := by unfold eigenBound; positivity
  have hph : 0 ≤ phaseConstant M / D.scale i := div_nonneg (phaseConstant_pos hM).le hS.le
  have hI : 0 ≤ GrowingMode.coneConstant gap (modalConstant M u) := by
    unfold GrowingMode.coneConstant
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith [hE.2.1])) hgap.le
  have hD := hF.2.2.2
  change |PrimaryODE.transversePrimary _ _ _ _ _ / PrimaryODE.radialPrimary _ _ _ _ _ -
    PrimaryODE.referenceProfile (a.c0 i) u (a.length i) v| ≤ _ at hD
  have hG := hD.trans (mul_le_mul_of_nonneg_right
    (show 4 * |PrimaryODE.referenceProfile (a.c0 i) u (a.length i) v| ≤ 4 * eigenBound M by linarith)
    (div_nonneg hI hS.le))
  exact (add_le_add (show (2*(1+|a.slope i (p,v)|)+4*(|a.slope i (p,v)|+
        |PrimaryODE.referenceProfile (a.c0 i) u (a.length i) v|)) *
          (phaseConstant M / D.scale i) / a.B i ≤ geometricRatioConstant M u / D.scale i by
      calc
        _ ≤ (2*(1+3*M)+4*(3*M+eigenBound M)) * (phaseConstant M / D.scale i) / a.B i :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hph) hB.le
        _ ≤ (2*(1+3*M)+4*(3*M+eigenBound M)) * (phaseConstant M / D.scale i) / normalLower M u :=
          div_le_div_of_nonneg_left (mul_nonneg hT hph) (normalLower_pos hM) hR
        _ = _ := by unfold geometricRatioConstant; ring) hG).trans_eq (by unfold ratioConstant; ring)

/-- The actual uncut primary is compared with the central signed model.
The two errors have the concentration-compatible orders `1/L` and
`|v-L/2|/L`; no covariance convergence is a hypothesis. -/
theorem primary_center_error i j (hsign : a.sigma i = phaseSign j)
    {p} (hp : p ∈ D.carrier i) {gap} (hgap : 0 < gap)
    (hg : ∀ v ∈ Icc 0 (a.length i),
      gap ≤ ViscousPropagator.referenceEigenvalue (a.lam i) u (a.length i) v)
    (hcone : 2 * GrowingMode.coneConstant gap (modalConstant M u) ≤ D.scale i)
    {v} (hv : v ∈ Icc 0 (a.length i)) k :
    |PrimaryPulseBounds.normalizedPulse (a.frame i) (a.lam i) u (a.length i)
          (p,v / a.length i) k.succ /
        PrimaryPulseBounds.normalizedPulse (a.frame i) (a.lam i) u (a.length i)
          (p,v / a.length i) 0 - modelMatrix (a.c0 i) u (a.K i) k j| ≤
      ((2*r0*ChartScales.Tg) * ratioConstant M u gap) / a.length i +
        ((M+1)*u) * |v-a.length i/2| / a.length i := by
  have hB := a.length_pos hr i
  have hS : 0 < D.scale i := zero_lt_one.trans_le (D.one_le_scale i)
  have hH : a.length i ≤ (2*r0*ChartScales.Tg) * D.scale i := by
    simpa [FamilyData.length, a.scale_eq i] using
      (ChartScales.slotLength_bounds r0 h hr.le hh (hlarge i).four_le).2
  have hF := primary_ratio_error a hh hr hM hu huM hL hslot hlarge i hp hgap hg hcone hv
  have hG : |a.slope i (p,v) - phaseSign j*u| = u*|v-a.length i/2|/a.length i := by
    simpa [FamilyData.slope, hsign] using signedSlot_center hu.le hB j v
  have hC := modelVector_lipschitz (a.c0 i) (a.slope i (p,v)) (phaseSign j*u) (a.K i) (a.unit i)
  rw [hG] at hC
  have hE : ‖pulseRatio (a.frame i) (a.lam i) u (a.length i) p v -
      modelVector (a.c0 i) (phaseSign j*u) (a.K i)‖ ≤
      ratioConstant M u gap / D.scale i + ((M+1)*u)*|v-a.length i/2|/a.length i := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    apply add_le_add hF
    apply hC.trans
    calc
      _ ≤ (M+1) * (u*|v-a.length i/2|/a.length i) :=
        mul_le_mul_of_nonneg_right (by linarith [(a.ratio_bound i).2]) (by positivity)
      _ = _ := by ring
  have hD : ratioConstant M u gap / D.scale i ≤
      ((2*r0*ChartScales.Tg) * ratioConstant M u gap) / a.length i := by
    apply (div_le_div_iff₀ hS hB).2
    linarith [mul_le_mul_of_nonneg_left hH (ratioConstant_nonneg (u := u) hM hgap)]
  have hA := (PiLp.norm_apply_le
    (pulseRatio (a.frame i) (a.lam i) u (a.length i) p v -
      modelVector (a.c0 i) (phaseSign j*u) (a.K i)) k)
  have he : (pulseRatio (a.frame i) (a.lam i) u (a.length i) p v -
      modelVector (a.c0 i) (phaseSign j*u) (a.K i)) k =
      PrimaryPulseBounds.normalizedPulse (a.frame i) (a.lam i) u (a.length i)
          (p,v / a.length i) k.succ /
        PrimaryPulseBounds.normalizedPulse (a.frame i) (a.lam i) u (a.length i)
          (p,v / a.length i) 0 - modelMatrix (a.c0 i) u (a.K i) k j := by
    rw [PiLp.sub_apply, modelVector_column]
    fin_cases k <;> rfl
  rw [he, norm_eq_abs] at hA
  exact hA.trans (hE.trans (add_le_add_left hD _))

end FamilyRatio

section FamilyPair

open BasePhaseGeometry PrimaryCovarianceBounds

variable {ι : Type*} {D : PhaseJetBounds.Domain ι Slow} {h r0 u M : ℝ}

/-- The two signs share the same actual representative. -/
structure CompatiblePair (a : Fin 2 → FamilyData D h r0 u M) : Prop where
  band : ∀ j i, (a j).band i = (a 0).band i
  ratio : ∀ j i, (a j).c0 i = (a 0).c0 i
  transverse : ∀ j i, (a j).K i = (a 0).K i
  sign : ∀ j i, (a j).sigma i = phaseSign j

/-- The native finite covariance with the original joint label. -/
noncomputable def familyCovariance (vr vt : TorusInverse.Plane)
    (a : Fin 2 → FamilyData D h r0 u M) (i : ι) (p : Slow) : Mat2 :=
  PrimaryPulseBounds.primaryCovariance
    (fun j i => PartitionedCovariance.nativePrefactor vr vt r0 *
      ChartScales.timeCoefficient h ((a j).band i) * (a j).length i)
    (fun j => (a j).frame) (fun j => (a j).lam) (fun _ _ => u)
    (fun j => (a j).length) i p

/-- Uniform finite-matrix bounds follow from the actual constructed
phases and their ODEs.  The model point only records the common
representative and a unit target direction. -/
theorem exists_family_bounds vr vt
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (hh : 0 ≤ h) (hr : 0 < r0) (hM : 1 ≤ M) (hu : 0 < u) (huM : u ≤ M)
    (hL : 1 / (2*r0) ≤ M) (hslot : 4*r0*ChartScales.Tg ≤ M)
    {eta} (heta : 0 < eta) :
    ∃ N, 4 ≤ N ∧ ∃ detGap entryBound inverseLower,
      0 < detGap ∧ 1 ≤ entryBound ∧ 0 < inverseLower ∧
      ∀ (ι : Type*) (D : PhaseJetBounds.Domain ι Slow)
        (a : Fin 2 → FamilyData D h r0 u M), CompatiblePair a →
        (∀ j i, LargeBand h M u ((a j).band i)) →
      ∀ i, N ≤ (a 0).band i → ∀ p ∈ D.carrier i, ∀ T,
        ((a 0).c0 i, (a 0).K i, T) ∈ modelSet M u eta →
      ∀ zeta, 0 ≤ zeta →
        ZeroOrderBounds (sqrt (ChartScales.S ((a 0).band i)))
          detGap entryBound inverseLower zeta (familyCovariance vr vt a i p)
          (FlatCovariance.scaledTarget zeta (T ·)) := by
  let R : Set (ℝ × ℝ) := Icc (1/M) M ×ˢ {u}
  obtain ⟨gap, b, B, hJ, hb, hB, hG⟩ := compact_reference_bounds (isCompact_Icc.prod (isCompact_singleton) : IsCompact R)
    Prod.fst Prod.snd continuous_fst.continuousOn continuous_snd.continuousOn
    (fun z hz => (one_div_pos.2 (zero_lt_one.trans_le hM)).trans_le hz.1.1)
    (fun z hz => by simpa [mem_singleton_iff.1 hz.2] using hu)
  let Kslot := 2*r0*ChartScales.Tg
  let Clo := primaryLower (modalConstant M u) (dampingConstant M) Kslot
  let Chi := primaryUpper (modalConstant M u) (dampingConstant M) Kslot
  have hF := error_constants_nonneg (u := u) hM
  obtain ⟨hH0, hT0, hQ⟩ : (∀ i j, ContinuousOn (fun p => modelMatrix p.1 u p.2.1 i j) (modelSet M u eta)) ∧
    (∀ i, ContinuousOn (fun p => p.2.2 i) (modelSet M u eta)) ∧
    ∀ p ∈ modelSet M u eta,
      SmoothCovariance.StrictCone (modelMatrix p.1 u p.2.1) (p.2.2 ·) := by
    refine ⟨fun i j => ((fun u (i j : Fin 2) ↦ show Continuous (fun p : ModelPoint => modelMatrix p.1 u p.2.1 i j) by
        simp_rw [modelMatrix_column]
        fun_prop) u i j).continuousOn,
      fun i => (show Continuous (fun p : ModelPoint => p.2.2 i) by fun_prop).continuousOn, ?_⟩
    intro p hp
    have hc : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos (one_div_pos.2 (zero_lt_one.trans_le hM)))
    exact (fun {c u eta : ℝ} {K T : Plane}
        (hc : c < 0) (hu : 0 < u) (heta : 0 < eta) (hK : ‖K‖ = 1)
        (hm : eta ≤ modelNormal K T)
        (hr : |c * modelTransverse K T| ≤
          (PrimaryRepresentatives.slopeRatio u - eta) * modelNormal K T) ↦ show SmoothCovariance.StrictCone (modelMatrix c u K) (T ·) by
        have hmp : 0 < modelNormal K T := heta.trans_le hm
        have hN : |c * modelTransverse K T / modelNormal K T| <
            u / sqrt (1 + u ^ 2) := by
          rw [abs_div, abs_of_pos hmp]
          apply (div_lt_iff₀ hmp).2
          have hh := mul_pos heta hmp
          change |c * modelTransverse K T| < PrimaryRepresentatives.slopeRatio u * modelNormal K T
          linarith
        have hO := PulseCovariance.signedModel_strictCone hc hu (Covariance.cone_of_ratio hmp hN)
        have basisMatrix_det : (basisMatrix K).det = -1 := by
          have hs := ViscousPropagator.plane_norm_sq K
          rw [hK, one_pow] at hs
          simp [basisMatrix, det_fin_two, ite_true, show (1 : Fin 2) ≠ 0 by decide,
            ite_false]
          change -K 1 * K 1 - K 0 * K 0 = -1
          linarith
        have hh := (fun {B H : Mat2} {T : Vec2} hB
            (hH : SmoothCovariance.StrictCone H T) ↦ show SmoothCovariance.StrictCone (B * H) (B.mulVec T) by
            apply (SmoothCovariance.weights_pos_iff _ _).1
            intro j
            rw [((fun {H : Mat2} {T z : Vec2} hd (he : H.mulVec z = T) ↦ show SmoothCovariance.weights H T = z by
                  rw [← SmoothCovariance.inverse_formula H T hd, ← he, mulVec_mulVec,
                    nonsing_inv_mul H (isUnit_iff_ne_zero.2 hd), one_mulVec]) (by rw [det_mul]; exact mul_ne_zero hB hH.det_ne_zero)
                (by rw [← mulVec_mulVec, SmoothCovariance.reconstruct H T hH.det_ne_zero]) : SmoothCovariance.weights (B * H) (B.mulVec T) = SmoothCovariance.weights H T)]
            exact hH.weights_pos j) (B := basisMatrix K) (by rw [basisMatrix_det]; norm_num) hO
        rwa [(show (basisMatrix K).mulVec (Covariance.target (modelNormal K T) (modelTransverse K T)) =
         (T ·) by
            have hs := ViscousPropagator.plane_norm_sq K
            rw [hK, one_pow] at hs
            ext i
            fin_cases i <;>
              simp [basisMatrix, Covariance.target, modelNormal, modelTransverse, mulVec,
                dotProduct, Fin.sum_univ_two, PiLp.inner_apply, MovingFrameODE.quarterTurn] <;>
              linarith [congrArg (fun x => x * T 0) hs, congrArg (fun x => x * T 1) hs])] at hh) hc hu heta hp.2.1 hp.2.2.2.1 hp.2.2.2.2
  obtain ⟨N0, hU, detGap, entryBound, inverseLower, hd, he, hi, hR⟩ :=
    compact_chart_pair_bounds ((fun (M u eta : ℝ) ↦ show IsCompact (modelSet M u eta) by
        have hP : IsCompact ((Icc (-M) (-(1 / M))) ×ˢ
            (Metric.sphere (0 : Plane) 1 ×ˢ Metric.sphere (0 : Plane) 1)) :=
          isCompact_Icc.prod ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1))
        convert! hP.inter_right ((isClosed_le continuous_const modelNormal_continuous).inter
            (isClosed_le (continuous_fst.mul (continuous_snd.snd.inner continuous_snd.fst : Continuous (fun p => modelTransverse p.2.1 p.2.2))).abs
              (continuous_const.mul modelNormal_continuous))) using 1
        ext p
        simp [modelSet, mem_ofPred_eq, mem_inter_iff, mem_prod, Metric.mem_sphere,
          dist_zero_right]
        tauto) M u eta)
      (fun p => modelMatrix p.1 u p.2.1) (fun p k => p.2.2 k) hH0 hT0 hQ vr vt hdet
      (B := B) hr hh (primaryLower_pos _ _ _) (primaryUpper_pos _ _ _) hb (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.le) ChartScales.Tg_pos.le : 0 ≤ Kslot) (ratioConstant_nonneg hM hJ) : 0 ≤ Kslot * ratioConstant M u gap) (by positivity : 0 ≤ (M+1)*u)
  obtain ⟨N1, hV, hN1⟩ := eventually_slow_large (2*GrowingMode.coneConstant gap (modalConstant M u))
  obtain ⟨N2, hW, hN2⟩ := eventually_slotRadius_large hr hh 1
  refine ⟨max N0 (max N1 N2), hU.trans (le_max_left _ _),
    detGap, entryBound, inverseLower, hd, he, hi, ?_⟩
  intro ι D a hc hC i hn p hp T hT zeta hS
  have hD (j : Fin 2) : (a j).length i = ChartScales.slotLength r0 h ((a 0).band i) := by
    simp [FamilyData.length, hc.band]
  have hA (j : Fin 2) := coefficient_continuous (a j) hh hr hM hu huM hL hslot (hC j) i
  have hk (j : Fin 2) := (a j).kinematics hh hr hM
    (by simpa [abs_of_pos hu] using huM) hL hslot i (hC j i) hp
  have hG (j : Fin 2) := hG ((a j).lam i,u) ⟨(a j).lambda_bound i, rfl⟩
    ((a j).length i) ((a j).length_pos hr i)
  have hI : 2*GrowingMode.coneConstant gap (modalConstant M u) ≤ D.scale i := by
    rw [(a 0).scale_eq i]
    exact hN1 _ ((le_max_left _ _).trans ((le_max_right _ _).trans hn) : N1 ≤ (a 0).band i)
  let P : Fin 2 → PartitionedCovariance.Pulse := fun j =>
    PrimaryPulseBounds.canonicalPrimaryPulse ((a j).frame i) ((a j).lam i) u
      ((a j).length_pos hr i) (D.carrier i) (hA j) p hp (hk j)
  have heq : familyCovariance vr vt a i p =
      PartitionedCovariance.pairMatrix vr vt r0
        (fun _ => ChartScales.timeCoefficient h ((a 0).band i)) P := PrimaryPulseBounds.primaryCovariance_eq_canonicalPairMatrix _ _ _ _ _ i
      (D.carrier i) p hp (fun j => (a j).length_pos hr i) hA hk vr vt r0
      (fun _ => ChartScales.timeCoefficient h ((a 0).band i))
      (fun j => by rw [hc.band j i])
  rw [heq]
  exact (hR ((a 0).band i) ((le_max_left _ _).trans hn : N0 ≤ (a 0).band i) (((a 0).c0 i),((a 0).K i),T) hT P (fun j ↦ show PulseCovariance.PulseBounds (slotRadius r0 h ((a 0).band i))
      Clo Chi b B (P j).ψ (P j).x by
      have hE := (a j).coefficientControl hh hr hM hu huM hL hslot i (hC j i) hp
      apply canonicalPrimaryPulse_bounds ((a j).frame i) ((a j).lam i) u
        ((a j).length_pos hr i) (hN2 _ ((le_max_right _ _).trans ((le_max_right _ _).trans hn) : N2 ≤ (a 0).band i))
        (by rw [slotRadius_sq hr, hD j])
        (D.carrier i) (hA j) p hp (hk j) hJ hb hB hF.2.1 hF.2.2 (zero_lt_one.trans_le (D.one_le_scale i) : 0 < D.scale i) hI
      · simpa [Kslot, FamilyData.length, (a j).scale_eq i] using
            (ChartScales.slotLength_bounds r0 h hr.le hh (hC j i).four_le).2
      · exact hE.eigenvalue
      · exact hE.errors
      · exact hE.viscosity
      · exact hG j) (fun (j k : Fin 2) v
      hv ↦ show |(P j).t v k / (P j).x v - modelMatrix ((a 0).c0 i) u ((a 0).K i) k j| ≤
        Kslot*ratioConstant M u gap / ChartScales.slotLength r0 h ((a 0).band i) +
          ((M+1)*u)*|v-ChartScales.slotLength r0 h ((a 0).band i)/2| /
            ChartScales.slotLength r0 h ((a 0).band i) by
      have hv' : v ∈ Icc 0 ((a j).length i) := by rwa [hD j]
      rw [canonicalPrimaryPulse_ratio _ _ _ _ _ _ _ _ _ hv']
      simpa [hD j, hc.ratio j i, hc.transverse j i, Kslot] using
        primary_center_error (a j) hh hr hM hu huM hL hslot (hC j) i j (hc.sign j i)
          hp hJ (fun v hv => (hG j v hv).1) hI hv' k) zeta hS)

end FamilyPair

section Prepared

open PrimaryGeometryAssembly PrimaryCovarianceBounds

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)
    {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
    (a : Prepared H v upper B r0 N0)

theorem prepared_pair : CompatiblePair (family H v a) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The mixed target margin is supplied by the actual closed profile
direction and its actual positive representative. -/
theorem prepared_model_mem L {p : Slow}
    (hp : p ∈ PositiveRepresentatives.positivePart (referenceSet W))
    (hpL : p ∈ (domain W a.N).carrier L) :
    ((family H v a 0).c0 L, (family H v a 0).K L, a.target p) ∈
      modelSet a.M a.u a.eta := by
  have hA := a.target_margin L p hp hpL
  have hB := (a.cone L).c0_neg
  have hcb := (family H v a 0).ratio_bound L
  have hm : a.eta ≤ modelNormal ((family H v a 0).K L) (a.target p) := by
    change a.eta ≤ -⟪a.target p, MovingFrameODE.quarterTurn
      (PrimaryRepresentatives.transverseDirection (shear H v (representative W L)))⟫_ℝ
    rw [PrimaryRepresentatives.quarterTurn_transverseDirection]
    linarith [hA.1]
  refine ⟨?_, (family H v a 0).unit L, a.target_unit p hp.1, hm, ?_⟩
  · change -a.M ≤ PrimaryRepresentatives.c0 _ _ ∧ PrimaryRepresentatives.c0 _ _ ≤ -(1/a.M)
    change 1/a.M ≤ |PrimaryRepresentatives.c0 _ _| ∧ |PrimaryRepresentatives.c0 _ _| ≤ a.M at hcb
    rw [abs_of_neg hB] at hcb
    constructor <;> linarith
  · have hC := a.eta_pos.trans_le hm
    exact (div_le_iff₀ hC).1 (show |(family H v a 0).c0 L *
        modelTransverse ((family H v a 0).K L) (a.target p)| /
          modelNormal ((family H v a 0).K L) (a.target p) ≤
        PrimaryRepresentatives.slopeRatio a.u - a.eta by
        have hn : ⟪a.target p, PrimaryRepresentatives.normalDirection
            (shear H v (representative W L))⟫_ℝ < 0 := by linarith [a.eta_pos, hA.1]
        rw [abs_div, abs_of_neg hn] at hA
        change |PrimaryRepresentatives.c0 _ _ * ⟪a.target p,
            PrimaryRepresentatives.transverseDirection _⟫_ℝ| /
            -⟪a.target p, MovingFrameODE.quarterTurn (PrimaryRepresentatives.transverseDirection _)⟫_ℝ ≤ _
        rw [PrimaryRepresentatives.quarterTurn_transverseDirection]
        linarith [hA.2])

noncomputable def preparedCovariance (vr vt : TorusInverse.Plane) : Index W a.N → Slow → Mat2 :=
  familyCovariance vr vt (family H v a)

theorem preparedCovariance_eq_construction vr vt hr0 :
    preparedCovariance H v a vr vt = PrimaryPulseBounds.primaryCovariance
      (fun _ L => PartitionedCovariance.nativePrefactor vr vt r0 *
        ChartScales.timeCoefficient F.data.h (BaseChartJets.cellBand L) *
          ChartScales.slotLength r0 F.data.h (BaseChartJets.cellBand L))
      (fun j => (construction H v a hr0 j).frame)
      (fun j => (construction H v a hr0 j).lam)
      (fun j => (construction H v a hr0 j).u)
      (fun j => (construction H v a hr0 j).L) := rfl

/-- One later cutoff, with all representatives, targets and phases kept
fixed, supplies the actual normalized determinant and inverse bounds. -/
theorem exists_prepared_bounds vr vt
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (hr0 : 0 < r0) :
    ∃ N, a.N ≤ N ∧ ∃ detGap entryBound inverseLower,
      0 < detGap ∧ 1 ≤ entryBound ∧ 0 < inverseLower ∧
      ∀ (L : Index W a.N), N ≤ BaseChartJets.cellBand L → ∀ p : Slow,
        p ∈ PositiveRepresentatives.positivePart (referenceSet W) →
        p ∈ (domain W a.N).carrier L → ∀ zeta, 0 ≤ zeta →
        ZeroOrderBounds (sqrt (ChartScales.S (BaseChartJets.cellBand L)))
          detGap entryBound inverseLower zeta (preparedCovariance H v a vr vt L p)
          (FlatCovariance.scaledTarget zeta (a.target p ·)) := by
  obtain ⟨N, hN4, dg, eb, il, hd, he, hi, hb⟩ := exists_family_bounds vr vt hdet
    F.data.h_pos.le hr0 a.one_le_M a.u_pos a.u_le a.length_bound a.slot_bound a.eta_pos
  refine ⟨max a.N N, le_max_left _ _, dg, eb, il, hd, he, hi, ?_⟩
  intro L hL p hp hpL zeta hA
  exact hb (Index W a.N) (domain W a.N) (family H v a) (prepared_pair H v a)
    (fun _ L => a.large _ L.property) L ((le_max_right _ _).trans hL) p hpL (a.target p)
    (prepared_model_mem H v a L hp hpL) zeta hA

end Prepared

section MovingWeight

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

noncomputable def leftRadius : ℝ := sqrt (2 * NominalConeAssembly.activeLeft W)
noncomputable def rightRadius : ℝ := sqrt (2 * NominalConeAssembly.activeRight W)

theorem leftRadius_pos : 0 < leftRadius W := sqrt_pos.2 (mul_pos (by norm_num) (NominalConeAssembly.activeLeft_pos W))

theorem rightRadius_pos : 0 < rightRadius W := sqrt_pos.2 (mul_pos (by norm_num) (LeadingStressWeights.activeRight_pos W))

theorem radii_ordered : leftRadius W < rightRadius W :=
  sqrt_lt_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos W).le)
    (mul_lt_mul_of_pos_left (PrimaryGeometryAssembly.active_order (W := W)) (by norm_num))

/-- These are the radial-log coefficients of the very same product
weight, not a replacement weight with a faster decay. -/
noncomputable def stripWeight (r : ℝ) : ℝ :=
  WeightedRadialPrimitive.zeta (FinalSlowBase.edgeExponent W / 4) 1
    (WeightedRadialPrimitive.logLength (leftRadius W) (rightRadius W))
    (WeightedRadialPrimitive.logPosition (leftRadius W) r)

theorem stripWeight_nonneg r : 0 ≤ stripWeight W r :=
  mul_nonneg (FlatCutoff.edge_nonneg _ _) (FlatCutoff.edge_nonneg _ _)

theorem edge_double c x : FlatCutoff.edge c (2*x) = FlatCutoff.edge (c/4) x := by
  by_cases hx : 0 < x
  · grind [FlatCutoff.edge_of_pos _ hx, FlatCutoff.edge_of_pos]
  · rw [FlatCutoff.edge_of_nonpos _ (by linarith), FlatCutoff.edge_of_nonpos _ (le_of_not_gt hx)]

theorem log_square_half {r} (hr : 0 < r) :
    log (r^2/2) = 2*log r - log 2 := by grind [log_pow, log_div, pow_ne_zero]

noncomputable def profileRadius (h : ℝ) (p : Slow) : ℝ :=
  p.1 / sqrt (BaseChartJets.normalizedCoordinates h p).1

noncomputable def movingWeight (p : Slow) : ℝ := stripWeight W (profileRadius F.data.h p)

theorem movingWeight_nonneg p : 0 ≤ movingWeight W p := stripWeight_nonneg W _

theorem profileRadius_pos {p} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    0 < profileRadius F.data.h p := div_pos hR (sqrt_pos.2 (BaseChartJets.normalizedCoordinates_q_pos
    F.data.h_pos F.data.h_lt_half hT))

theorem profileRadius_sq {p} (hT : 0 < p.2.2) :
    (profileRadius F.data.h p)^2/2 = (BaseChartJets.normalizedCoordinates F.data.h p).2.1 := by
  have hq := BaseChartJets.normalizedCoordinates_q_pos F.data.h_pos F.data.h_lt_half hT
  unfold profileRadius
  rw [div_pow, sq_sqrt hq.le, BaseChartJets.normalizedCoordinates_eq]
  unfold SimilarityHomogeneity.chartX SimilarityCoordinates.coordinateX SimilarityHomogeneity.chartQ
  ring

theorem movingWeight_eq {p} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    movingWeight W p = FinalSlowBase.weight W (BaseChartJets.normalizedCoordinates F.data.h p).2 := by
  rw [movingWeight, (fun (r eta : ℝ) (hr : 0 < r) ↦ show stripWeight W r = FinalSlowBase.weight W (r^2/2,eta) by
      have ha := leftRadius_pos W
      have hb := rightRadius_pos W
      have hC : (leftRadius W)^2/2 = NominalConeAssembly.activeLeft W := by grind [leftRadius, sq_sqrt, mul_nonneg, NominalConeAssembly.activeLeft_pos]
      have hD : (rightRadius W)^2/2 = NominalConeAssembly.activeRight W := by grind [rightRadius, sq_sqrt, mul_nonneg, LeadingStressWeights.activeRight_pos]
      have hA := log_square_half ha
      have hB := log_square_half hb
      rw [hC] at hA
      rw [hD] at hB
      have hl : log (r^2/2) - FinalSlowBase.logLeft W =
          2 * WeightedRadialPrimitive.logPosition (leftRadius W) r := by
        rw [FinalSlowBase.logLeft, WeightedRadialPrimitive.logPosition,
          log_div hr.ne' ha.ne', log_square_half hr, hA]
        ring
      have hh : FinalSlowBase.logRight W - log (r^2/2) =
          2 * (WeightedRadialPrimitive.logLength (leftRadius W) (rightRadius W) -
            WeightedRadialPrimitive.logPosition (leftRadius W) r) := by
        rw [FinalSlowBase.logRight, WeightedRadialPrimitive.logLength,
          WeightedRadialPrimitive.logPosition, log_div hb.ne' ha.ne',
          log_div hr.ne' ha.ne', log_square_half hr, hB]
        ring
      unfold FinalSlowBase.weight BaseResidual.activeZeta ActiveAnnulusWeight.radialWeight
      rw [ite_eq_left (by positivity : 0 < r^2/2)]
      unfold ActiveAnnulusWeight.weight
      rw [hl, hh, edge_double, edge_double]
      norm_num [stripWeight, WeightedRadialPrimitive.zeta]) _ _ (profileRadius_pos hT hR), profileRadius_sq hT]

/-- The mean-variable ordering `(R,((T,Z),Y))` uses exactly the same
normalized point `(R,(Z,T))`. -/
noncomputable def meanPoint (x : LocalSignedRequest.Point) : Slow :=
  (x.1,(x.2.1.2,x.2.1.1))

theorem meanPoint_scalar x :
    (BaseChartJets.normalizedCoordinates F.data.h (meanPoint x)).1 =
      MeanRankUpdate.chartQ (2*F.data.h) x := by
  rw [BaseChartJets.normalizedCoordinates_eq]
  rfl

/-- Exact equality with the strip used for the signed correction. -/
theorem movingStripData_zeta (U : LocalSignedRequest.SlowRegion (2*F.data.h))
    epsilon S hepsilon
    hepsilon_one hS
    x :
    (LocalSignedRequest.movingStripData U (leftRadius W) (rightRadius W)
      (FinalSlowBase.edgeExponent W/4) 1 (leftRadius_pos W)
      (div_pos (FinalSlowBase.edgeExponent_pos W) (by norm_num)) (by norm_num)
      epsilon S hepsilon hepsilon_one hS).zeta x = movingWeight W (meanPoint x) := by
  unfold movingWeight profileRadius
  rw [meanPoint_scalar]
  rfl

end MovingWeight

section ActualTarget

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

/-- The literal leading covariance target in its own normalized band. -/
noncomputable def actualTarget (p : Slow) : Plane :=
  (BaseChartJets.normalizedCoordinates F.data.h p).1 ^ (-CoordinateAlgebra.A F.data.h - 1/2) •
    ProfileSpectralCone.stressVector v.profiles F.data.h
      (BaseChartJets.normalizedCoordinates F.data.h p).2

noncomputable def targetAmplitude (p : Slow) : ℝ :=
  (BaseChartJets.normalizedCoordinates F.data.h p).1 ^ (-CoordinateAlgebra.A F.data.h - 1/2) *
    ‖ProfileSpectralCone.stressVector v.profiles F.data.h
      (BaseChartJets.normalizedCoordinates F.data.h p).2‖

theorem targetAmplitude_nonneg {p} (hT : 0 < p.2.2) : 0 ≤ targetAmplitude v p :=
  mul_nonneg (rpow_pos_of_pos (BaseChartJets.normalizedCoordinates_q_pos
    F.data.h_pos F.data.h_lt_half hT) _).le (norm_nonneg _)

theorem stress_norm_le_plane (w : ℝ × ℝ) :
    ‖FinalSlowBase.leadingStress v w‖ ≤ ‖ProfileSpectralCone.stressVector v.profiles F.data.h w‖ := by
  apply max_le
  · exact PiLp.norm_apply_le (ProfileSpectralCone.stressVector v.profiles F.data.h w) 0
  · exact PiLp.norm_apply_le (ProfileSpectralCone.stressVector v.profiles F.data.h w) 1

theorem targetAmplitude_lower (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ c, 0 < c ∧ ∀ p ∈ PositiveRepresentatives.positivePart
      (PrimaryGeometryAssembly.referenceSet W),
      (BaseChartJets.normalizedCoordinates F.data.h p).2.1 ∈
        Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      c * movingWeight W p ≤ targetAmplitude v p := by
  let K := AlignedProfileSpectralCone.referenceSet W
  have hK := AlignedProfileSpectralCone.referenceSet_compact W
  have hs : ContinuousOn (fun p => PositiveRepresentatives.stableQ F.data.h p ^
      (-CoordinateAlgebra.A F.data.h - 1/2)) K := by
    intro p hp
    have hp' := AlignedProfileSpectralCone.reference_point W hp
    exact ((PositiveRepresentatives.stableQ_smoothAt F.data.h_pos.le F.data.h_lt_half.le hp'.stable).rpow_const_of_ne
      hp'.scalar.ne').continuousAt.continuousWithinAt
  obtain ⟨k, hk, hb⟩ := hK.exists_forall_le' hs (fun p hp =>
    rpow_pos_of_pos (AlignedProfileSpectralCone.reference_point W hp).scalar _)
  obtain ⟨m, hm, hmB⟩ := FinalSlowBase.leading_lowerBound v hcone
  refine ⟨k*m, mul_pos hk hm, ?_⟩
  intro p hp hx
  have hp' := AlignedProfileSpectralCone.reference_point W hp.1
  have hT : 0 < p.2.2 := hp.2
  have hB := (BaseChartJets.normalizedCoordinates_eta F.data.h_pos F.data.h_lt_half hT).le
  have hf := hb p hp.1
  rw [PositiveRepresentatives.stableQ_eq_chartQ F.data.h_pos F.data.h_lt_half hT] at hf
  have hA := (hmB _ (⟨hx, abs_le.1 hB⟩ : (BaseChartJets.normalizedCoordinates F.data.h p).2 ∈ FinalSlowBase.annulus W)).trans (stress_norm_le_plane v _)
  rw [movingWeight_eq W hT hp'.radius]
  unfold targetAmplitude
  calc
    k*m*FinalSlowBase.weight W _ = k*(m*FinalSlowBase.weight W _) := by ring
    _ ≤ k*‖ProfileSpectralCone.stressVector v.profiles F.data.h
        (BaseChartJets.normalizedCoordinates F.data.h p).2‖ :=
      mul_le_mul_of_nonneg_left hA hk.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa [BaseChartJets.normalizedCoordinates_eq] using hf : k ≤ (BaseChartJets.normalizedCoordinates F.data.h p).1 ^ (-CoordinateAlgebra.A F.data.h - 1/2)) (norm_nonneg _)

theorem actualTarget_eq_direction {upper} {B} {r0} {N0}
    (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0) {p : Slow}
    (hp : p ∈ PositiveRepresentatives.positivePart (PrimaryGeometryAssembly.referenceSet W))
    (hx : (BaseChartJets.normalizedCoordinates F.data.h p).2.1 ∈
      Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    actualTarget v p = targetAmplitude v p • a.target p := by
  rw [PrimaryGeometryAssembly.target_eq_normalized_stress H v a hp.1 hp.2 hx]
  unfold actualTarget targetAmplitude PrimaryRepresentatives.normalDirection
  by_cases hz : ProfileSpectralCone.stressVector v.profiles F.data.h
      (BaseChartJets.normalizedCoordinates F.data.h p).2 = 0
  · simp [hz, smul_zero]
  · rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), mul_one]

theorem stress_zero_of_not_active {w : ℝ × ℝ} (hw : 0 < w.1)
    (heta : w.2 ∈ Icc (-1 : ℝ) 1)
    (hx : ¬w.1 ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    ProfileSpectralCone.stressVector v.profiles F.data.h w = 0 := by
  have hz : LeadingStressWeights.stress v.profiles F.data.h w = 0 := by grind [LeadingStressWeights.stress_zero_before, LeadingStressWeights.stress_zero_after, lt_of_not_ge]
  ext k
  fin_cases k
  · exact congrArg Prod.fst hz
  · exact congrArg Prod.snd hz

theorem actualTarget_eq_direction_all {upper} {B} {r0} {N0}
    (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0) {p : Slow}
    (hp : p ∈ PositiveRepresentatives.positivePart (PrimaryGeometryAssembly.referenceSet W)) :
    actualTarget v p = targetAmplitude v p • a.target p := by
  by_cases hx : (BaseChartJets.normalizedCoordinates F.data.h p).2.1 ∈
      Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)
  · exact actualTarget_eq_direction H v a hp hx
  · have hp' := AlignedProfileSpectralCone.reference_point W hp.1
    have hX := ProfileSpectralCone.normalized_X_pos F.data.h_pos F.data.h_lt_half hp.2 hp'.radius
    have hA := (BaseChartJets.normalizedCoordinates_eta F.data.h_pos F.data.h_lt_half hp.2).le
    have hz := stress_zero_of_not_active v hX (abs_le.1 hA) hx
    simp [actualTarget, targetAmplitude, hz, smul_zero, norm_zero, mul_zero, zero_smul]

theorem targetAmplitude_lower_all (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ c, 0 < c ∧ ∀ p ∈ PositiveRepresentatives.positivePart
      (PrimaryGeometryAssembly.referenceSet W), c * movingWeight W p ≤ targetAmplitude v p := by
  obtain ⟨c, hc, hb⟩ := targetAmplitude_lower v hcone
  refine ⟨c, hc, ?_⟩
  intro p hp
  by_cases hx : (BaseChartJets.normalizedCoordinates F.data.h p).2.1 ∈
      Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)
  · exact hb p hp hx
  · have hp' := AlignedProfileSpectralCone.reference_point W hp.1
    rw [movingWeight_eq W hp.2 hp'.radius, (fun {w : ℝ × ℝ}
      (hx : ¬w.1 ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) ↦ show FinalSlowBase.weight W w = 0 by
        by_cases hl : w.1 ≤ NominalConeAssembly.activeLeft W
        · exact ActiveAnnulusWeight.radialWeight_zero_left _ _
            (by simpa [FinalSlowBase.logLeft, exp_log (NominalConeAssembly.activeLeft_pos W)] using hl)
        · have hr : NominalConeAssembly.activeRight W ≤ w.1 := by
            by_contra hn
            exact hx ⟨lt_of_not_ge hl, lt_of_not_ge hn⟩
          exact ActiveAnnulusWeight.radialWeight_zero_right _ _
            (by simpa [FinalSlowBase.logRight, exp_log (LeadingStressWeights.activeRight_pos W)] using hr)) hx, mul_zero]
    exact targetAmplitude_nonneg v hp.2

end ActualTarget

section FinalBounds

open PrimaryGeometryAssembly PrimaryCovarianceBounds

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)
    {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}
    (a : Prepared H v upper B r0 N0)

/-- The actual primary covariance and the actual leading target satisfy
all order-zero hypotheses used for positive square-root weights, with
the same moving flat weight through both closed attachment edges. -/
theorem exists_actual_bounds (hcone : LeadingStressWeights.FullTrueCone v)
    vr vt (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (hr0 : 0 < r0) :
    ∃ N, a.N ≤ N ∧ ∃ detGap entryBound inverseLower,
      0 < detGap ∧ 1 ≤ entryBound ∧ 0 < inverseLower ∧
      ∀ (L : Index W a.N), N ≤ BaseChartJets.cellBand L → ∀ p : Slow,
        p ∈ PositiveRepresentatives.positivePart (referenceSet W) →
        p ∈ (domain W a.N).carrier L →
        ZeroOrderBounds (sqrt (ChartScales.S (BaseChartJets.cellBand L)))
          detGap entryBound inverseLower (movingWeight W p)
          (preparedCovariance H v a vr vt L p) (actualTarget v p ·) := by
  obtain ⟨N, hN, dg, eb, il, hdg, heb, hil, hb⟩ := exists_prepared_bounds H v a vr vt hdet hr0
  obtain ⟨c, hc, hcb⟩ := targetAmplitude_lower_all v hcone
  refine ⟨N, hN, dg, eb, il*c, hdg, heb, mul_pos hil hc, ?_⟩
  intro L hL p hp hpL
  have hA := hb L hL p hp hpL (targetAmplitude v p) (targetAmplitude_nonneg v hp.2)
  have hB : FlatCovariance.scaledTarget (targetAmplitude v p) (a.target p ·) =
      (actualTarget v p ·) := by
    rw [actualTarget_eq_direction_all H v a hp]
    rfl
  rw [hB] at hA
  refine ⟨hA.determinant, hA.entries, ?_⟩
  intro j
  calc
    (il*c)*sqrt (ChartScales.S (BaseChartJets.cellBand L))*movingWeight W p =
        (il*sqrt (ChartScales.S (BaseChartJets.cellBand L)))*(c*movingWeight W p) := by ring
    _ ≤ (il*sqrt (ChartScales.S (BaseChartJets.cellBand L)))*targetAmplitude v p :=
      mul_le_mul_of_nonneg_left (hcb p hp) (mul_nonneg hil.le (sqrt_nonneg _))
    _ ≤ _ := hA.weights j

theorem restricted_covariance vr vt N hN
    (L : Index W N) p :
    preparedCovariance H v (a.restrict N hN) vr vt L p =
      preparedCovariance H v a vr vt (earlierIndex hN L) p := rfl

/-- A single final band threshold suffices.  Restriction retains the
original representative, carrier and phase on each surviving label. -/
theorem exists_restricted_actual_bounds (hcone : LeadingStressWeights.FullTrueCone v)
    vr vt (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (hr0 : 0 < r0) :
    ∃ N, ∃ hN, ∃ detGap entryBound inverseLower,
      0 < detGap ∧ 1 ≤ entryBound ∧ 0 < inverseLower ∧
      ∀ (L : Index W N) (p : Slow),
        p ∈ PositiveRepresentatives.positivePart (referenceSet W) →
        p ∈ (domain W N).carrier L →
        ZeroOrderBounds (sqrt (ChartScales.S (BaseChartJets.cellBand L)))
          detGap entryBound inverseLower (movingWeight W p)
          (preparedCovariance H v (a.restrict N hN) vr vt L p) (actualTarget v p ·) := by
  obtain ⟨N, hN, dg, eb, il, hdg, heb, hil, hb⟩ := exists_actual_bounds H v a hcone vr vt hdet hr0
  refine ⟨N, hN, dg, eb, il, hdg, heb, hil, ?_⟩
  intro L p hp hpL
  rw [restricted_covariance H v a vr vt]
  exact hb (earlierIndex hN L) L.property p hp hpL

/-- The source profile supplies the whole geometry.  There is no extra
target orientation, determinant, inverse-weight or ODE-error input. -/
theorem exists_constructed_bounds (hcone : LeadingStressWeights.FullTrueCone v)
    upper B r0 (hr0 : 0 < r0)
    (hbox : 2 * NominalConeAssembly.activeRight W ≤ FinalSlowBase.boxRadius W upper)
    N0 vr vt (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) :
    ∃ a : Prepared H v upper B r0 N0, ∃ detGap entryBound inverseLower,
      0 < detGap ∧ 1 ≤ entryBound ∧ 0 < inverseLower ∧
      ∀ (L : Index W a.N) (p : Slow),
        p ∈ PositiveRepresentatives.positivePart (referenceSet W) →
        p ∈ (domain W a.N).carrier L →
        ZeroOrderBounds (sqrt (ChartScales.S (BaseChartJets.cellBand L)))
          detGap entryBound inverseLower (movingWeight W p)
          (preparedCovariance H v a vr vt L p) (actualTarget v p ·) := by
  let a := prepared H v hcone upper B r0 hbox N0
  obtain ⟨N, hN, dg, eb, il, hdg, heb, hil, hb⟩ :=
    exists_restricted_actual_bounds H v a hcone vr vt hdet hr0
  exact ⟨a.restrict N hN, dg, eb, il, hdg, heb, hil, hb⟩

end FinalBounds

end NavierStokes.PrimaryTargetBounds

end
