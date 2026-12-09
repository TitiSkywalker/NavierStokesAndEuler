module

public import NavierStokes.GaugeStateCoherence
public import NavierStokes.CommonBaseContext
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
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
public import Init.Meta
public import Init.Meta.Defs
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import NavierStokes.CopyAngularInvariance
open Real

@[expose] public section

/-!
# The actual fixed-base residual in every common chart

Pressure and error are normalized values of the same final Cartesian base.
The equation is derived from its proved residual identity on the entire
free auxiliary lift, rather than only on a physical graph.
-/

noncomputable section

namespace NavierStokes.ActualBaseResidual

open Set Filter Function HarmonicCalculus PhysicalResidualBridge
open scoped ContDiff Topology BigOperators


section Pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative calculation permits a non-unit source viscosity and a
non-injective coordinate map. This is used to keep every auxiliary value free. -/
theorem graphResidual_scaled_viscosity {Ω} {U} {Γ}
    {l v ε μ} {R} {Vr Vθ Vz Vt}
    {Sr Sθ Sz St} {r}
    (G : PullbackData Ω U Γ l v R Vr Vθ Vz Vt Sr Sθ Sz St r)
    (hl : l ≠ 0) (hμ : μ = v * ε / l)
    {a} {p : F → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) U)
    (hp : ContDiffOn ℝ ∞ p U) {x : E} (hx : x ∈ Ω) (hr : r x ≠ 0) i :
    graphResidual μ r Sr Sθ Sz St (fun y j => v * a (Γ y) j)
      (fun y => v ^ 2 * p (Γ y)) x i =
      v ^ 2 * l * graphResidual ε R Vr Vθ Vz Vt a p (Γ x) i := by
  have hdΓ := (G.smooth.contDiffAt (G.source_open.mem_nhds hx)).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hda j := ((ha j).contDiffAt (G.target_open.mem_nhds (G.mapsTo hx))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hdp := (hp.contDiffAt (G.target_open.mem_nhds (G.mapsTo hx))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hθ (y : E) (hy : y ∈ Ω) : fderiv ℝ Γ y (Sθ y) = (1 : ℝ) • Vθ (Γ y) := by
    simpa only [one_smul] using G.angular y hy
  rw [hμ]
  fin_cases i <;>
    simp only [graphResidual, LinearWaveResidual.realTransport,
      LinearWaveResidual.realFrameLaplacian, LinearWaveResidual.realAngularGenerator,
      cylindricalLaplacian, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one, (fun j c ↦ along_scaled_pull c l hdΓ (hda j) (G.radial x hx)), (fun j c ↦ along_scaled_pull c 1 hdΓ (hda j) (hθ x hx)), (fun j c ↦ along_scaled_pull c l hdΓ (hda j) (G.axial x hx)), (fun j c ↦ along_scaled_pull c (v * l) hdΓ (hda j) (G.temporal x hx)), (fun j c ↦ along_twice_scaled_pull c l G.source_open G.target_open G.smooth
          G.mapsTo G.radial_smooth (ha j) G.radial hx), (fun j c ↦ along_twice_scaled_pull c 1 G.source_open G.target_open G.smooth
          G.mapsTo G.angular_smooth (ha j) hθ hx), (fun j c ↦ along_twice_scaled_pull c l G.source_open G.target_open G.smooth
          G.mapsTo G.axial_smooth (ha j) G.axial hx), (along_scaled_pull (v ^ 2) l hdΓ hdp (G.radial x hx)), (along_scaled_pull (v ^ 2) 1 hdΓ hdp (hθ x hx)), (along_scaled_pull (v ^ 2) l hdΓ hdp (G.axial x hx)),
      smul_eq_mul, G.radius x hx] <;>
    field_simp [hl, hr] ; ring


/-- The full residual depends only on germs, including its second derivatives. -/
theorem graphResidual_congr {U} (hU : IsOpen U) ε
    R Vr Vθ Vz Vt {a b} {p q}
    (ha : ∀ j, EqOn (a · j) (b · j) U) (hp : EqOn p q U)
    {x : E} (hx : x ∈ U) i :
    graphResidual ε R Vr Vθ Vz Vt a p x i = graphResidual ε R Vr Vθ Vz Vt b q x i := by
  fin_cases i <;> simp [graphResidual, LinearWaveResidual.realTransport,
    LinearWaveResidual.realFrameLaplacian, LinearWaveResidual.realAngularGenerator,
    cylindricalLaplacian, Matrix.cons_val_zero, Matrix.cons_val_one,
    (funext fun j => ha j hx : a x = b x), (fun V j ↦ along_congr (V := V) hU (ha j) hx), (fun V j ↦ (along_congr (V := V) hU (fun y hy => along_congr (V := V) hU (ha j) hy) hx)), (fun V ↦ along_congr (V := V) hU hp hx)]


end Pullback

abbrev Point := CommonBaseContext.Point
abbrev Full := Point × ℝ
abbrev Space := ProblemStatement.Space
abbrev SpaceTime := ProblemStatement.SpaceTime

noncomputable def domain : Set Full := {x | 0 < x.1.1 ∧ 0 < x.1.2.1.1}

noncomputable def timeDomain : Set Full := {x | 0 < x.1.2.1.1}

theorem domain_open : IsOpen domain :=
  (isOpen_lt continuous_const continuous_fst.fst).inter
    (isOpen_lt continuous_const continuous_fst.snd.fst.fst)

noncomputable def cylinderLinear (h Q : ℝ) : Full →L[ℝ] SpaceTime where
  toFun x := (-Q * x.1.2.1.1,
    AxisymmetricResidual.pack (sqrt Q * x.1.1) x.2
      (Q ^ CoordinateAlgebra.D h * x.1.2.1.2))
  map_add' x y := by
    apply Prod.ext
    · change -Q * (x.1.2.1.1 + y.1.2.1.1) = -Q * x.1.2.1.1 + -Q * y.1.2.1.1
      ring
    · ext i
      fin_cases i <;> simp [AxisymmetricResidual.pack] <;> ring
  map_smul' c x := by
    apply Prod.ext
    · change -Q * (c * x.1.2.1.1) = c * (-Q * x.1.2.1.1)
      ring
    · ext i
      fin_cases i <;> simp [AxisymmetricResidual.pack] <;> ring
  cont := by
    apply Continuous.prodMk
    · exact continuous_const.mul continuous_fst.snd.fst.fst
    · exact (((continuous_const.mul continuous_fst.fst).smul continuous_const).add
        (continuous_snd.smul continuous_const)).add
          ((continuous_const.mul continuous_fst.snd.fst.snd).smul continuous_const)

noncomputable def cylinderPoint (h Q : ℝ) (x : Full) : SpaceTime :=
  (1 - Q * x.1.2.1.1, AxisymmetricResidual.pack (sqrt Q * x.1.1) x.2
    (Q ^ CoordinateAlgebra.D h * x.1.2.1.2))

theorem cylinderPoint_eq h Q x :
    cylinderPoint h Q x = (1, 0) + cylinderLinear h Q x := by
  apply Prod.ext
  · change 1 - Q * x.1.2.1.1 = 1 + -Q * x.1.2.1.1
    ring
  · aesop

theorem cylinderPoint_smooth h Q : ContDiff ℝ ∞ (cylinderPoint h Q) := by
  rw [(funext (cylinderPoint_eq h Q) : cylinderPoint h Q = fun x => (1, 0) + cylinderLinear h Q x)]
  exact contDiff_const.add (cylinderLinear h Q).contDiff

theorem cylinderPoint_hasFDerivAt h Q x :
    HasFDerivAt (cylinderPoint h Q) (cylinderLinear h Q) x := by
  rw [(funext (cylinderPoint_eq h Q) : cylinderPoint h Q = fun x => (1, 0) + cylinderLinear h Q x)]
  apply (cylinderLinear h Q).hasFDerivAt.const_add (1, 0)

noncomputable def physicalPoint (h Q : ℝ) (x : Full) : SpaceTime :=
  ((cylinderPoint h Q x).1, CylindricalResidual.chart (cylinderPoint h Q x).2)

theorem physicalPoint_smooth h Q : ContDiff ℝ ∞ (physicalPoint h Q) :=
  (cylinderPoint_smooth h Q).fst.prodMk
    (CylindricalResidual.contDiff_chart.comp (cylinderPoint_smooth h Q).snd)

theorem physicalPoint_time {h Q} (hQ : 0 < Q) {x}
    (hx : 0 < x.1.2.1.1) : (physicalPoint h Q x).1 < 1 := by
  change 1 - Q * x.1.2.1.1 < 1
  linarith [mul_pos hQ hx]

theorem profilePoint_chart t (q : Space) :
    AxisymmetricFields.profilePoint t (CylindricalResidual.chart q) =
      (t, ((q 0) ^ 2 / 2, q 2)) := by grind [AxisymmetricFields.profilePoint, AxisymmetricFields.radialEnergy, CylindricalResidual.chart, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two, cos_sq_add_sin_sq]

attribute [local simp] CylindricalResidual.chart

attribute [local simp] cylinderPoint

theorem physicalPoint_zero_angle h n x :
    physicalPoint h (ChartScales.Q n) (x, 0) = BaseContextAssembly.physicalPoint h n x := by
  apply Prod.ext
  · rfl
  ext i
  fin_cases i <;>
    simp [physicalPoint,
      BaseContextAssembly.physicalPoint, BaseChartJets.bandPoint]


/-- The elementary power identities used by the actual chart differential. -/
theorem scale_identities {Q} (hQ : 0 < Q) h :
    Q ^ CoordinateAlgebra.D h * Q ^ h = sqrt Q ∧
    Q * Q ^ h = Q ^ CoordinateAlgebra.A h * sqrt Q ∧
    Q ^ h = Q ^ CoordinateAlgebra.A h * 1 / sqrt Q ∧
    (Q ^ CoordinateAlgebra.A h) ^ 2 * sqrt Q =
      Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) := by
  rw [sqrt_eq_rpow]
  have hA (a b : ℝ) := (rpow_add hQ a b).symm
  constructor
  · grind [CoordinateAlgebra.D]
  constructor
  · nth_rw 1 [← rpow_one Q]
    rw [hA, hA]
    congr 1
    simp [CoordinateAlgebra.A]
    ring
  constructor
  · rw [mul_one, ← rpow_sub hQ]
    congr 1
    simp [CoordinateAlgebra.A]
  · rw [← rpow_mul_natCast hQ.le, hA]
    congr 1
    norm_num
    ring

attribute [local simp] LinearWaveResidual.spaceDirection

attribute [local simp] ProblemStatement.coordinateVector

attribute [local simp] cylinderLinear

attribute [local simp] PhysicalResidualTZ.graphRadialTZ_eq

attribute [local simp] ScaledGraph.radial

/-- The cylinder pullback forgets the auxiliary coordinate. Its derivative
still matches all common-chart directions, whatever the common cover index. -/
theorem cylinderPullback {Q} (hQ : 0 < Q) h k :
    PullbackData domain BaseResidual.past (cylinderPoint h Q)
      (sqrt Q) (Q ^ CoordinateAlgebra.A h)
      LinearWaveResidual.coordinateRadius
      (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
      (LinearWaveResidual.spaceDirection 2) LinearWaveResidual.physicalTimeDirection
      (PhysicalResidualTZ.graphRadialTZ (commonGraph Q h k)) PhysicalResidualTZ.graphAngularTZ
      (PhysicalResidualTZ.graphAxialTZ (commonGraph Q h k))
      (PhysicalResidualTZ.graphTemporalTZ (commonGraph Q h k)) ScaledGraph.radius where
  source_open := domain_open
  target_open := BaseResidual.past_isOpen
  smooth := (cylinderPoint_smooth h Q).contDiffOn
  mapsTo := fun x hx => ⟨physicalPoint_time (h := h) hQ hx.2, mem_univ _⟩
  radial_smooth := contDiff_const.contDiffOn
  angular_smooth := contDiff_const.contDiffOn
  axial_smooth := contDiff_const.contDiffOn
  radial := by
    intro x hx
    simp only [(cylinderPoint_hasFDerivAt h Q x).fderiv]
    apply Prod.ext
    · simp
    · ext i
      fin_cases i <;> simp
  angular := by
    intro x hx
    rw [(cylinderPoint_hasFDerivAt h Q x).fderiv]
    apply Prod.ext
    · simp [PhysicalResidualTZ.graphAngularTZ_eq, ScaledGraph.angular]
    · ext i
      fin_cases i <;> simp [PhysicalResidualTZ.graphAngularTZ_eq, ScaledGraph.angular]
  axial := by
    intro x hx
    rw [(cylinderPoint_hasFDerivAt h Q x).fderiv]
    apply Prod.ext
    · simp [PhysicalResidualTZ.graphAxialTZ_apply]
    · ext i
      fin_cases i <;>
        simp [PhysicalResidualTZ.graphAxialTZ_apply, commonGraph,
          (scale_identities hQ h).1]
  temporal := by
    intro x hx
    rw [(cylinderPoint_hasFDerivAt h Q x).fderiv]
    apply Prod.ext
    · simpa [PhysicalResidualTZ.graphTemporalTZ_apply, commonGraph,
        LinearWaveResidual.physicalTimeDirection] using (scale_identities hQ h).2.1
    · ext i
      fin_cases i <;>
        simp [PhysicalResidualTZ.graphTemporalTZ_apply,
          LinearWaveResidual.physicalTimeDirection]
  radius := by
    intro x hx
    simp [LinearWaveResidual.coordinateRadius, ScaledGraph.radius]


section CylindricalRegularity

noncomputable def cartesianCylinder (x : SpaceTime) : SpaceTime :=
  (x.1, CylindricalResidual.chart x.2)

theorem cartesianCylinder_smooth : ContDiff ℝ ∞ cartesianCylinder :=
  contDiff_fst.prodMk (CylindricalResidual.contDiff_chart.comp contDiff_snd)

theorem velocityComponents_smooth {u : ProblemStatement.VelocityField}
    (hu : ContDiffOn ℝ ∞ u BaseResidual.past) :
    ContDiffOn ℝ ∞ (CylindricalResidual.velocityComponents u) BaseResidual.past := (CylindricalResidual.contDiff_frame.comp (((AxisymmetricFields.projection 1).contDiff.comp contDiff_snd).neg : ContDiff ℝ ∞ (fun x : SpaceTime => -(x.2 1)))).contDiffOn.clm_apply (hu.comp cartesianCylinder_smooth.contDiffOn (fun _ hx => hx))

end CylindricalRegularity

noncomputable def profileAtScale (h Q : ℝ) (x : Point) : AxisymmetricFields.ProfilePoint :=
  (1 - Q * x.2.1.1, (Q * x.1 ^ 2 / 2, Q ^ CoordinateAlgebra.D h * x.2.1.2))

noncomputable def profileJacobian (h Q : ℝ) (x : Point) : Point →L[ℝ] AxisymmetricFields.ProfilePoint :=
  ((-Q) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod
  (((Q * x.1) • ContinuousLinearMap.fst ℝ ℝ _).prod
    ((Q ^ CoordinateAlgebra.D h) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))))

theorem profileJacobian_apply h Q x d :
    profileJacobian h Q x d =
      (-Q * d.2.1.1, (Q * x.1 * d.1, Q ^ CoordinateAlgebra.D h * d.2.1.2)) := rfl

/-- A direct derivative calculation for the normalized stress profile. -/
theorem normalized_profile_radialDiv
    (o : MeanIncrementBounds.Operators Point) n
    (hR : o.radius = fun x => x.1) (heR : o.eR = (1, (0, 0)))
    {w : ℝ × ℝ} (hvR : o.vR = (0, (0, w)))
    {Q} (hQ : 0 < Q) h k (S : AxisymmetricFields.Profile)
    {x} (hx : 0 < x.1)
    (hS : DifferentiableAt ℝ S (profileAtScale h Q x)) :
    o.radialDiv k (fun _ y => Q ^ (2 * CoordinateAlgebra.A h) * S (profileAtScale h Q y)) n x =
      Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) *
        LeadingStress.radialDivergence k S (profileAtScale h Q x) := by
  have hd := (hS.hasFDerivAt.comp x ((show HasFDerivAt (profileAtScale h Q) (profileJacobian h Q x) x by
      have hr := (hasFDerivAt_id (𝕜 := ℝ) x).fst
      convert! (((((hasFDerivAt_id (𝕜 := ℝ) x).snd.fst.fst).const_mul Q).const_sub 1).prodMk
          ((((hr.mul hr).const_mul Q).const_mul (1 / 2 : ℝ)).prodMk
            (((hasFDerivAt_id (𝕜 := ℝ) x).snd.fst.snd).const_mul (Q ^ CoordinateAlgebra.D h)))) using 1
      · simp [profileAtScale, pow_two]
        grind [profileAtScale, pow_two]
      · ext <;> simp [profileJacobian, smul_eq_mul]
        ring))).const_mul
    (Q ^ (2 * CoordinateAlgebra.A h))
  dsimp only [comp_def] at hd
  simp only [MeanIncrementBounds.Operators.radialDiv, MeanIncrementBounds.Operators.dr,
    WeightedClasses.graphDerivative, hd.fderiv, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, (show profileJacobian h Q x o.eR = (Q * x.1) • (0, (1, 0)) by
        rw [heR, profileJacobian_apply]
        simp), (show profileJacobian h Q x o.vR = 0 by rw [hvR, profileJacobian_apply]; simp), map_zero, map_smul,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, MeanIncrementBounds.Operators.invRadius,
    hR, smul_eq_mul, mul_zero, add_zero]
  rw [LeadingStress.radialDivergence, (show sqrt (2 * (profileAtScale h Q x).2.1) = sqrt Q * x.1 by
      change sqrt (2 * (Q * x.1 ^ 2 / 2)) = _
      rw [show 2 * (Q * x.1 ^ 2 / 2) = Q * x.1 ^ 2 by ring,
        sqrt_mul hQ.le, sqrt_sq_eq_abs, abs_of_pos hx]), (show Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) =
      Q ^ (2 * CoordinateAlgebra.A h) * sqrt Q by rw [rpow_add hQ, sqrt_eq_rpow])]
  unfold SimilarityProfile.partialS
  field_simp [hx.ne', (sqrt_pos.2 hQ).ne']
  ring_nf
  rw [sq_sqrt hQ.le]
  ring

/-- Exact cancellation of a positive band ratio, at every real exponent. -/
theorem band_power_product n m (a : ℝ) :
    ChartScales.Q m ^ a * (ChartScales.Q n / ChartScales.Q m) ^ a = ChartScales.Q n ^ a := by
  rw [div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le]
  field_simp [(rpow_pos_of_pos (ChartScales.Q_pos m) a).ne']

theorem physicalPoint_bandChart h n m k (x : Point) theta :
    physicalPoint h (ChartScales.Q m) (GaugeStateCoherence.bandChartEquiv h n m k x, theta) =
      physicalPoint h (ChartScales.Q n) (x, theta) := by grind [physicalPoint, cylinderPoint, GaugeStateCoherence.bandChartEquiv_apply, GaugeStateCoherence.bandSlowEquiv_apply, GaugeStateCoherence.bandScale, (ChartScales.Q_pos m).ne', AxisymmetricResidual.pack, ProblemStatement.coordinateVector, sqrt_eq_rpow, ← mul_assoc, band_power_product, ChartScales.Q_pos, one_div]

section Actual

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W)
  {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld)
  (upper : ℝ) (B : ℕ)

/-- The normalized pressure of the actual summed base, at arbitrary positive scale. -/
noncomputable def pressureAtScale (Q : ℝ) (x : Full) : ℝ :=
  Q ^ (2 * CoordinateAlgebra.A F.data.h) *
    FinalSlowBase.pressure H v upper B (physicalPoint F.data.h Q x)

/-- The normalized Cartesian error, expressed in the cylindrical frame. -/
noncomputable def errorAtScale (Q : ℝ) (x : Full) : Fin 3 → ℝ := fun i =>
  Q ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) *
    CylindricalResidual.frame (-x.2)
      (FinalSlowBase.error H v upper B (physicalPoint F.data.h Q x)) i

noncomputable def velocityAtScale (Q : ℝ) (x : Full) : Fin 3 → ℝ := fun i =>
  Q ^ CoordinateAlgebra.A F.data.h *
    CylindricalResidual.frame (-x.2)
      (FinalSlowBase.velocity H v upper B (physicalPoint F.data.h Q x)) i

noncomputable def stressAtScale (Q : ℝ) (x : Full) : Fin 3 → ℝ := fun i =>
  Q ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) *
    CylindricalResidual.frame (-x.2)
      (FinalSlowBase.stressForce H v upper B (physicalPoint F.data.h Q x)) i

noncomputable def basePressure (n : ℕ) : Full → ℝ :=
  pressureAtScale H v upper B (ChartScales.Q n)

noncomputable def baseError (n : ℕ) : Full → Fin 3 → ℝ :=
  errorAtScale H v upper B (ChartScales.Q n)

theorem pressureAtScale_smooth {Q} (hQ : 0 < Q) :
    ContDiffOn ℝ ∞ (pressureAtScale H v upper B Q) timeDomain :=
  contDiffOn_const.mul ((FinalSlowBase.pressure_smooth H v upper B).comp
    (physicalPoint_smooth F.data.h Q).contDiffOn (fun _ hx => ⟨physicalPoint_time (h := F.data.h) hQ hx, mem_univ _⟩))

theorem errorAtScale_smooth {Q} (hQ : 0 < Q) i :
    ContDiffOn ℝ ∞ (errorAtScale H v upper B Q · i) timeDomain := contDiffOn_const.mul ((AxisymmetricFields.projection i).contDiff.comp_contDiffOn ((CylindricalResidual.contDiff_frame.comp contDiff_snd.neg).contDiffOn.clm_apply ((FinalSlowBase.error_smooth H v upper B).comp
      (physicalPoint_smooth F.data.h Q).contDiffOn (fun _ hx => ⟨physicalPoint_time (h := F.data.h) hQ hx, Set.mem_univ _⟩))))

theorem basePressure_smooth n :
    ContDiffOn ℝ ∞ (basePressure H v upper B n) timeDomain :=
  pressureAtScale_smooth H v upper B (ChartScales.Q_pos n)

theorem baseError_smooth n i :
    ContDiffOn ℝ ∞ (baseError H v upper B n · i) timeDomain :=
  errorAtScale_smooth H v upper B (ChartScales.Q_pos n) i

/-- The actual base PDE after anisotropic scaling. No auxiliary point is
restricted to the image of a physical graph. -/
theorem scaled_residual {Q} (hQ : 0 < Q) k {x} (hx : x ∈ domain)
    i :
    graphResidual (Q ^ F.data.h) ScaledGraph.radius
      (PhysicalResidualTZ.graphRadialTZ (commonGraph Q F.data.h k))
      PhysicalResidualTZ.graphAngularTZ
      (PhysicalResidualTZ.graphAxialTZ (commonGraph Q F.data.h k))
      (PhysicalResidualTZ.graphTemporalTZ (commonGraph Q F.data.h k))
      (velocityAtScale H v upper B Q) (pressureAtScale H v upper B Q) x i =
      stressAtScale H v upper B Q x i + errorAtScale H v upper B Q x i := by
  have hu := velocityComponents_smooth (FinalSlowBase.velocity_smooth H v upper B)
  have pressurePullback_smooth {p : ProblemStatement.PressureField}
      (hp : ContDiffOn ℝ ∞ p BaseResidual.past) :
      ContDiffOn ℝ ∞ (CylindricalResidual.pressurePullback p) BaseResidual.past := hp.comp cartesianCylinder_smooth.contDiffOn (fun _ hx => hx)
  have hp := pressurePullback_smooth (FinalSlowBase.pressure_smooth H v upper B)
  have huc (j : Fin 3) : ContDiffOn ℝ ∞
      (CylindricalResidual.velocityComponents (FinalSlowBase.velocity H v upper B) · j)
      BaseResidual.past := (AxisymmetricFields.projection j).contDiff.comp_contDiffOn hu
  have hA := graphResidual_scaled_viscosity (cylinderPullback hQ F.data.h k)
    (sqrt_pos.2 hQ).ne' (scale_identities hQ F.data.h).2.2.1 huc hp hx hx.1.ne' i
  have hB : (fun y j => Q ^ CoordinateAlgebra.A F.data.h *
      CylindricalResidual.velocityComponents (FinalSlowBase.velocity H v upper B)
        (cylinderPoint F.data.h Q y) j) = velocityAtScale H v upper B Q := by
    funext y j
    simp only [velocityAtScale, CylindricalResidual.velocityComponents,
      CylindricalResidual.components, cylinderPoint, AxisymmetricResidual.pack_one, physicalPoint]
  rw [hB, (show (fun y => (Q ^ CoordinateAlgebra.A F.data.h) ^ 2 *
      CylindricalResidual.pressurePullback (FinalSlowBase.pressure H v upper B)
        (cylinderPoint F.data.h Q y)) = pressureAtScale H v upper B Q by
      funext y
      rw [(show (Q ^ CoordinateAlgebra.A F.data.h) ^ 2 =
        Q ^ (2 * CoordinateAlgebra.A F.data.h) by
          rw [← rpow_mul_natCast hQ.le]
          congr 1
          norm_num
          ring)]
      rfl), (scale_identities hQ F.data.h).2.2.2] at hA
  rw [hA]
  erw [congrFun (graphResidual_eq_cylindrical BaseResidual.past_isOpen hu hp (⟨physicalPoint_time (h := F.data.h) hQ hx.2, mem_univ _⟩ : cylinderPoint F.data.h Q x ∈ BaseResidual.past)) i]
  have hf := congrArg (CylindricalResidual.frame (-x.2)) (CylindricalResidual.navierStokesResidual_cylindrical
      (((FinalSlowBase.velocity_smooth H v upper B).contDiffAt
          (BaseResidual.past_isOpen.mem_nhds
            ⟨physicalPoint_time (h := F.data.h) hQ hx.2, mem_univ _⟩)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (((FinalSlowBase.pressure_smooth H v upper B).contDiffAt
          (BaseResidual.past_isOpen.mem_nhds
            ⟨physicalPoint_time (h := F.data.h) hQ hx.2, mem_univ _⟩)).differentiableAt (by simp)) (show 0 < (cylinderPoint F.data.h Q x).2 0 by
          simpa only [cylinderPoint, AxisymmetricResidual.pack_zero] using
            mul_pos (sqrt_pos.2 hQ) hx.1))
  simp only [cylinderPoint, AxisymmetricResidual.pack_one,
    CylindricalResidual.frame_inverse] at hf
  rw [← congrArg (fun z => z i) hf]
  erw [FinalSlowBase.residual_identity H v upper B (physicalPoint F.data.h Q x)]
  simp only [stressAtScale, errorAtScale, map_add, PiLp.add_apply]
  ring

/-- Cylindrical components of the actual summed velocity equal its values on
the zero-angle ray. This uses its defining curl, including every slow order. -/
theorem actual_velocity_components {t} (ht : t < 1) (q : Space) :
    CylindricalResidual.frame (-(q 1))
      (FinalSlowBase.velocity H v upper B (t, CylindricalResidual.chart q)) =
    FinalSlowBase.velocity H v upper B (t, AxisymmetricResidual.pack (q 0) 0 (q 2)) := by
  let a := FinalSlowBase.scales H v upper B
  let d := FinalSlowBase.coefficients H v
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have ha := FinalSlowBase.scales_strictMono H v upper B
  have hd := FinalSlowBase.coefficients_smooth H v
  have hH (z : Space) : DifferentiableAt ℝ
      (SlowBorelBase.streamFactor a F.data.h W.axis.normalization d)
      (AxisymmetricFields.profilePoint t z) :=
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1
      (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 0)
      (-CoordinateAlgebra.A F.data.h) ht).differentiableAt (by simp)
  have hK (z : Space) : DifferentiableAt ℝ
      (SlowBorelBase.swirlPotential a F.data.h W.axis.normalization d)
      (AxisymmetricFields.profilePoint t z) :=
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1
      (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 1)
      (1 / 2 - CoordinateAlgebra.A F.data.h) ht).differentiableAt (by simp)
  change CylindricalResidual.frame (-(q 1))
      (AxisymmetricFields.velocity _ _ (t, CylindricalResidual.chart q)) =
    AxisymmetricFields.velocity _ _ (t, AxisymmetricResidual.pack (q 0) 0 (q 2))
  rw [AxisymmetricResidual.velocity_from_potential_at _ _ _ _ (hH _) (hK _),
    AxisymmetricResidual.velocity_from_potential_at _ _ _ _ (hH _) (hK _)]
  exact (fun (b f u : AxisymmetricFields.Profile) t q ↦ show CylindricalResidual.frame (-(q 1))
        (AxisymmetricResidual.velocity b f u (t, CylindricalResidual.chart q)) =
      AxisymmetricResidual.velocity b f u (t, AxisymmetricResidual.pack (q 0) 0 (q 2)) by
      simp only [AxisymmetricResidual.velocity, AxisymmetricResidual.componentX,
        AxisymmetricResidual.componentY, AxisymmetricResidual.lift, profilePoint_chart, (show AxisymmetricFields.profilePoint t (AxisymmetricResidual.pack (q 0) 0 (q 2)) =
          (t, ((q 0)^2 / 2, q 2)) by simp [AxisymmetricFields.profilePoint, AxisymmetricFields.radialEnergy])]
      rw [CylindricalResidual.frame_apply]
      ext i
      fin_cases i <;> simp [AxisymmetricResidual.pack,
        cos_neg, sin_neg]
      · grind [cos_sq_add_sin_sq]
      · linear_combination (q 0 * f (t, ((q 0)^2 / 2, q 2))) * cos_sq_add_sin_sq (q 1)) _ _ _ _ _

/-- The directly normalized velocity is exactly the fixed base stored by
`CommonBaseContext`; the common cover index affects only derivative directions. -/
theorem velocityAtScale_eq_baseComponents index n {x}
    (hx : x ∈ domain) :
    velocityAtScale H v upper B (ChartScales.Q n) x =
      baseComponents (CommonBaseContext.context H v upper B index) n x := by
  have hc := actual_velocity_components H v upper B (physicalPoint_time (h := F.data.h) (ChartScales.Q_pos n) hx.2)
    (cylinderPoint F.data.h (ChartScales.Q n) x).2
  erw [(show ((cylinderPoint F.data.h (ChartScales.Q n) x).1,
      AxisymmetricResidual.pack ((cylinderPoint F.data.h (ChartScales.Q n) x).2 0) 0
        ((cylinderPoint F.data.h (ChartScales.Q n) x).2 2)) =
      BaseContextAssembly.physicalPoint F.data.h n x.1 by
      simpa [physicalPoint] using
        physicalPoint_zero_angle F.data.h n x.1)] at hc
  simp only [cylinderPoint, AxisymmetricResidual.pack_one] at hc
  change CylindricalResidual.frame (-x.2)
      (FinalSlowBase.velocity H v upper B (physicalPoint F.data.h (ChartScales.Q n) x)) = _ at hc
  ext i
  fin_cases i <;> simp only [velocityAtScale, hc, baseComponents]
  · aesop
  · exact (CommonBaseContext.context_angular_physical H v upper B index n hx.2 hx.1).symm
  · exact (CommonBaseContext.context_axial_physical H v upper B index n hx.2).symm


theorem profileAtScale_eq_physicalProfile n (x : Point) :
    AxisymmetricFields.profilePoint (BaseContextAssembly.physicalPoint F.data.h n x).1
      (BaseContextAssembly.physicalPoint F.data.h n x).2 =
      profileAtScale F.data.h (ChartScales.Q n) x := by
  rw [← physicalPoint_zero_angle F.data.h n x]
  exact (fun {h Q : ℝ} (hQ : 0 ≤ Q) x ↦ show AxisymmetricFields.profilePoint (physicalPoint h Q x).1 (physicalPoint h Q x).2 =
        (1 - Q * x.1.2.1.1, (Q * x.1.1 ^ 2 / 2, Q ^ CoordinateAlgebra.D h * x.1.2.1.2)) by
      rw [physicalPoint, profilePoint_chart]
      simp [cylinderPoint, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_two,
        mul_pow, sq_sqrt hQ]) (ChartScales.Q_pos n).le (x, 0)

theorem virtualTheta_eq index n {x : Point} (hx : 0 < x.1) :
    (CommonBaseContext.context H v upper B index).virtualTheta n x =
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h) *
        SlowBorelBase.baseStressTheta (FinalSlowBase.scales H v upper B)
          F.data.h W.axis.normalization (FinalSlowBase.coefficients H v)
            (profileAtScale F.data.h (ChartScales.Q n) x) := by
  change (BaseContextAssembly.virtualStress H v upper B n x).1 = _
  rw [BaseContextAssembly.virtualStress_eq_raw H v upper B n hx]
  change ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h) * _ = _
  rw [profileAtScale_eq_physicalProfile (F := F) n x]

theorem virtualAxial_eq index n {x : Point} (hx : 0 < x.1) :
    (CommonBaseContext.context H v upper B index).virtualAxial n x =
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h) *
        SlowBorelBase.baseStressAxial (FinalSlowBase.scales H v upper B)
          F.data.h W.axis.normalization (FinalSlowBase.coefficients H v)
            (profileAtScale F.data.h (ChartScales.Q n) x) := by
  change (BaseContextAssembly.virtualStress H v upper B n x).2 = _
  rw [BaseContextAssembly.virtualStress_eq_raw H v upper B n hx]
  change ChartScales.Q n ^ (2 * CoordinateAlgebra.A F.data.h) * _ = _
  rw [profileAtScale_eq_physicalProfile (F := F) n x]

/-- Equality of genuine germs transports both pieces of the radial operator. -/
theorem radialDiv_germ_eq (o : MeanIncrementBounds.Operators Point) k
    {f g} {n} {x}
    (he : f n =ᶠ[𝓝 x] g n) : o.radialDiv k f n x = o.radialDiv k g n x := by simp [MeanIncrementBounds.Operators.radialDiv, MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, he.fderiv_eq, he.self_of_nhds]

/-- The scaled physical stress force is exactly the fixed context's virtual
radial divergence, including its connection terms. -/
theorem stressAtScale_eq_virtualDivergence index n {x}
    (hx : x ∈ domain) :
    stressAtScale H v upper B (ChartScales.Q n) x =
      LiftedMeanResidual.virtualDivergence (CommonBaseContext.context H v upper B index) n x := by
  let c := CommonBaseContext.context H v upper B index
  let Q := ChartScales.Q n
  let Sθ := SlowBorelBase.baseStressTheta (FinalSlowBase.scales H v upper B)
    F.data.h W.axis.normalization (FinalSlowBase.coefficients H v)
  let Sz := SlowBorelBase.baseStressAxial (FinalSlowBase.scales H v upper B)
    F.data.h W.axis.normalization (FinalSlowBase.coefficients H v)
  have ht : (profileAtScale F.data.h Q x.1).1 < 1 :=
    physicalPoint_time (h := F.data.h) (ChartScales.Q_pos n) hx.2
  have hr : 0 < (cylinderPoint F.data.h Q x).2 0 := by
    simpa only [cylinderPoint, AxisymmetricResidual.pack_zero] using
      mul_pos (sqrt_pos.2 (ChartScales.Q_pos n)) hx.1
  have hs := (fun (theta axial : AxisymmetricFields.Profile)
      t q (hr : 0 < q 0) ↦ show CylindricalResidual.frame (-(q 1))
        (SlowResidualMatching.tangentialStressForce theta axial t (CylindricalResidual.chart q)) =
        AxisymmetricResidual.pack 0
          (-LeadingStress.radialDivergence 2 theta (t, ((q 0)^2 / 2, q 2)))
          (-LeadingStress.radialDivergence 1 axial (t, ((q 0)^2 / 2, q 2))) by
      have he : AxisymmetricFields.radialEnergy (CylindricalResidual.chart q) = (q 0)^2/2 :=
        congrArg (fun p => p.2.1) (profilePoint_chart t q)
      simp only [SlowResidualMatching.tangentialStressForce, (show sqrt (2 * AxisymmetricFields.radialEnergy (CylindricalResidual.chart q)) = q 0 by
          rw [he, show 2 * ((q 0)^2 / 2) = (q 0)^2 by ring,
            sqrt_sq_eq_abs, abs_of_pos hr]), profilePoint_chart]
      rw [CylindricalResidual.frame_apply]
      ext i
      fin_cases i <;> simp [AxisymmetricResidual.pack,
        cos_neg, sin_neg]
      · field_simp [hr.ne']
        ring
      · field_simp [hr.ne']
        linear_combination -(LeadingStress.radialDivergence 2 theta (t, ((q 0)^2/2, q 2))) *
          cos_sq_add_sin_sq (q 1)) Sθ Sz (cylinderPoint F.data.h Q x).1
    (cylinderPoint F.data.h Q x).2 hr
  rw [(show ((cylinderPoint F.data.h Q x).1,
      (((cylinderPoint F.data.h Q x).2 0)^2/2, (cylinderPoint F.data.h Q x).2 2)) =
      profileAtScale F.data.h Q x.1 by
      simp only [cylinderPoint, profileAtScale, AxisymmetricResidual.pack_zero,
        AxisymmetricResidual.pack_two, mul_pow, sq_sqrt (show 0 ≤ Q from (ChartScales.Q_pos n).le)])] at hs
  simp only [cylinderPoint, AxisymmetricResidual.pack_one] at hs
  ext i
  change Q ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) *
    (CylindricalResidual.frame (-x.2)
      (SlowResidualMatching.tangentialStressForce Sθ Sz (cylinderPoint F.data.h Q x).1
        (CylindricalResidual.chart (cylinderPoint F.data.h Q x).2))) i = _
  erw [hs]
  change Q ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) * _ =
    LiftedMeanResidual.virtualDivergence c n x i
  fin_cases i <;>
    simp only [LiftedMeanResidual.virtualDivergence, ((radialDiv_germ_eq c.operators 2 (show c.virtualTheta n =ᶠ[𝓝 x.1]
        (fun y => Q ^ (2 * CoordinateAlgebra.A F.data.h) * Sθ (profileAtScale F.data.h Q y)) by
          filter_upwards [(isOpen_lt continuous_const (continuous_fst : Continuous (fun y : Point => y.1))).mem_nhds hx.1] with y hy
          exact virtualTheta_eq H v upper B index n hy)).trans (normalized_profile_radialDiv c.operators n rfl rfl
              (w := TorusInverse.vector .radial) rfl (ChartScales.Q_pos n) F.data.h 2 Sθ hx.1 ((SlowBorelBase.physicalProfile_smoothAt (FinalSlowBase.scales_strictMono H v upper B)
                  F.data.h_pos F.data.h_lt_half (SlowBorelBase.bundleComponent_smooth
                    (FinalSlowBase.coefficients_smooth H v) W.axis.normalization 3)
                  (-CoordinateAlgebra.A F.data.h - 1 / 2) ht).differentiableAt (by simp) : DifferentiableAt ℝ Sθ (profileAtScale F.data.h Q x.1))) : c.operators.radialDiv 2 c.virtualTheta n x.1 =
      Q ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) *
        LeadingStress.radialDivergence 2 Sθ (profileAtScale F.data.h Q x.1)), ((radialDiv_germ_eq c.operators 1 (show c.virtualAxial n =ᶠ[𝓝 x.1]
        (fun y => Q ^ (2 * CoordinateAlgebra.A F.data.h) * Sz (profileAtScale F.data.h Q y)) by
          filter_upwards [(isOpen_lt continuous_const (continuous_fst : Continuous (fun y : Point => y.1))).mem_nhds hx.1] with y hy
          exact virtualAxial_eq H v upper B index n hy)).trans (normalized_profile_radialDiv c.operators n rfl rfl
              (w := TorusInverse.vector .radial) rfl (ChartScales.Q_pos n) F.data.h 1 Sz hx.1 ((SlowBorelBase.physicalProfile_smoothAt (FinalSlowBase.scales_strictMono H v upper B)
                  F.data.h_pos F.data.h_lt_half (SlowBorelBase.bundleComponent_smooth
                    (FinalSlowBase.coefficients_smooth H v) W.axis.normalization 4)
                  (-CoordinateAlgebra.A F.data.h - 1 / 2) ht).differentiableAt (by simp) : DifferentiableAt ℝ Sz (profileAtScale F.data.h Q x.1))) : c.operators.radialDiv 1 c.virtualAxial n x.1 =
      Q ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) *
        LeadingStress.radialDivergence 1 Sz (profileAtScale F.data.h Q x.1))] <;>
    simp [AxisymmetricResidual.pack]


theorem velocityAtScale_smooth {Q} (hQ : 0 < Q) i :
    ContDiffOn ℝ ∞ (velocityAtScale H v upper B Q · i) timeDomain := contDiffOn_const.mul ((AxisymmetricFields.projection i).contDiff.comp_contDiffOn ((CylindricalResidual.contDiff_frame.comp contDiff_snd.neg).contDiffOn.clm_apply ((FinalSlowBase.velocity_smooth H v upper B).comp
      (physicalPoint_smooth F.data.h Q).contDiffOn
        (fun _ hx => ⟨physicalPoint_time (h := F.data.h) hQ hx, Set.mem_univ _⟩))))

theorem baseComponents_smooth index n i :
    ContDiffOn ℝ ∞ (baseComponents (CommonBaseContext.context H v upper B index) n · i)
      domain := by
  apply ((velocityAtScale_smooth H v upper B (ChartScales.Q_pos n) i).mono
      (show domain ⊆ timeDomain from fun _ hx => hx.2)).congr
  intro x hx
  exact (congrFun (velocityAtScale_eq_baseComponents H v upper B index n hx) i).symm

/-- The fixed-base equation required by initialization, on the entire free
lift. It is derived from `FinalSlowBase.residual_identity`. -/
theorem fixed_base_residual index n {x} (hx : x ∈ domain) i :
    graphResidual (ChartScales.Q n ^ F.data.h) ScaledGraph.radius
      (PhysicalResidualTZ.graphRadialTZ (commonGraph (ChartScales.Q n) F.data.h (index n)))
      PhysicalResidualTZ.graphAngularTZ
      (PhysicalResidualTZ.graphAxialTZ (commonGraph (ChartScales.Q n) F.data.h (index n)))
      (PhysicalResidualTZ.graphTemporalTZ (commonGraph (ChartScales.Q n) F.data.h (index n)))
      (baseComponents (CommonBaseContext.context H v upper B index) n)
      (basePressure H v upper B n) x i =
      LiftedMeanResidual.virtualDivergence (CommonBaseContext.context H v upper B index) n x i +
        baseError H v upper B n x i := by
  rw [← (graphResidual_congr domain_open (ChartScales.Q n ^ F.data.h) ScaledGraph.radius
      (PhysicalResidualTZ.graphRadialTZ (commonGraph (ChartScales.Q n) F.data.h (index n)))
      PhysicalResidualTZ.graphAngularTZ
      (PhysicalResidualTZ.graphAxialTZ (commonGraph (ChartScales.Q n) F.data.h (index n)))
      (PhysicalResidualTZ.graphTemporalTZ (commonGraph (ChartScales.Q n) F.data.h (index n)))
      (fun j y hy => congrFun (velocityAtScale_eq_baseComponents H v upper B index n hy) j)
      (show EqOn (pressureAtScale H v upper B (ChartScales.Q n)) (basePressure H v upper B n) domain
        from fun _ _ => rfl) hx i), scaled_residual H v upper B (ChartScales.Q_pos n) (index n) hx,
    stressAtScale_eq_virtualDivergence H v upper B index n hx]
  rfl

theorem pressureAtScale_angle_eq Q x theta :
    pressureAtScale H v upper B Q (x, theta) = pressureAtScale H v upper B Q (x, 0) := by
  unfold pressureAtScale FinalSlowBase.pressure SlowBorelBase.basePressure
  simp only [physicalPoint, profilePoint_chart, cylinderPoint, AxisymmetricResidual.pack_zero,
    AxisymmetricResidual.pack_two]

theorem basePressure_angle_eq n x theta :
    basePressure H v upper B n (x, theta) = basePressure H v upper B n (x, 0) :=
  pressureAtScale_angle_eq H v upper B _ x theta

theorem baseError_angular_continuous n {x} (hx : 0 < x.2.1.1) i :
    Continuous (fun theta => baseError H v upper B n (x, theta) i) := by
  apply continuous_iff_continuousAt.2
  intro theta
  exact ((baseError_smooth H v upper B n i).contDiffAt
    ((isOpen_lt continuous_const continuous_fst.snd.fst.fst : IsOpen timeDomain).mem_nhds hx)).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt


/-- The pressure stored separately from the correction's pressure increment. -/
noncomputable def fixedPressure (n : ℕ) (x : Point) : ℝ := basePressure H v upper B n (x, 0)

theorem basePressure_eq_fixedPressure n x :
    basePressure H v upper B n x = fixedPressure H v upper B n x.1 :=
  basePressure_angle_eq H v upper B n x.1 x.2

theorem baseError_band n m k x theta i :
    baseError H v upper B n (x, theta) i =
      (ChartScales.Q n / ChartScales.Q m) ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) *
        baseError H v upper B m (GaugeStateCoherence.bandChartEquiv F.data.h n m k x, theta) i := by
  simp only [baseError, errorAtScale, physicalPoint_bandChart]
  rw [← mul_assoc, mul_comm ((ChartScales.Q n / ChartScales.Q m) ^ _) (ChartScales.Q m ^ _),
    band_power_product]

noncomputable def errorState : CorrectionState.State Point where
  mean := ⟨0, 0, 0⟩
  pressure := 0
  oscillation := 0
  oscillatoryPressure := 0
  errors := ⟨baseError H v upper B, 0, 0⟩

/-- The genuine excluded base error satisfies the full free-lift state law,
with constants dictated by the physical scaling. -/
theorem errorState_band (U : Set Point) n m k :
    PhysicalResidualNaturality.StateOn U (GaugeStateCoherence.bandChartEquiv F.data.h n m k)
      (GaugeStateCoherence.bandVelocityScale F.data.h n m) (GaugeStateCoherence.bandScale n m)
      (errorState H v upper B) (errorState H v upper B) n m := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp [errorState]
  · intro x hx; simp [errorState]
  · intro x hx; simp [errorState]
  · intro x hx; simp [errorState]
  · intro x hx theta i; simp [errorState]
  · intro x hx theta; simp [errorState]
  · intro x hx theta i
    simpa [errorState, (show GaugeStateCoherence.bandVelocityScale F.data.h n m *
      GaugeStateCoherence.bandVelocityScale F.data.h n m * GaugeStateCoherence.bandScale n m =
      (ChartScales.Q n / ChartScales.Q m) ^ (2 * CoordinateAlgebra.A F.data.h + 1 / 2) by
        unfold GaugeStateCoherence.bandVelocityScale GaugeStateCoherence.bandScale
        rw [← rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)),
          ← rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m))]
        congr 1
        ring)] using baseError_band H v upper B n m k x theta i
  · intro x hx theta i; simp [errorState]
  · intro x hx theta i; simp [errorState]

/-- The actual excluded error has no angular dependence on positive time
and radius; this follows from the proved base equation. -/
theorem baseError_angle_eq n {x} (hR : 0 < x.1) (hT : 0 < x.2.1.1)
    theta i :
    baseError H v upper B n (x, theta) i = baseError H v upper B n (x, 0) i := by
  let c := CommonBaseContext.context H v upper B (fun _ => 0)
  let G := commonGraph (ChartScales.Q n) F.data.h 0
  have hr : CopyAngularInvariance.Invariant (0, (1 : ℝ)) ScaledGraph.radius := by
    intro y t
    simp [ScaledGraph.radius]
  have ha : CopyAngularInvariance.Invariant (0, (1 : ℝ)) (baseComponents c n) := by
    intro y t
    simp [baseComponents]
  have hp : CopyAngularInvariance.Invariant (0, (1 : ℝ)) (basePressure H v upper B n) := by
    intro y t
    rw [basePressure_eq_fixedPressure, basePressure_eq_fixedPressure]
    simp
  have he := ((fun θ ε R
        (Vr Vθ Vz Vt : Full → Full) a p
        (hR : CopyAngularInvariance.Invariant θ R)
        (hr : CopyAngularInvariance.Invariant θ Vr) (hD : CopyAngularInvariance.Invariant θ Vθ)
        (hz : CopyAngularInvariance.Invariant θ Vz) (ht : CopyAngularInvariance.Invariant θ Vt)
        (ha : CopyAngularInvariance.Invariant θ a) (hp : CopyAngularInvariance.Invariant θ p)
        i ↦ show CopyAngularInvariance.Invariant θ (graphResidual ε R Vr Vθ Vz Vt a p · i) by
        intro x t
        have hB (V : Full → Full) (hV : CopyAngularInvariance.Invariant θ V) (j : Fin 3) :=
          ((ha.component j).along hV) x t
        have hC (V : Full → Full) (hV : CopyAngularInvariance.Invariant θ V) (j : Fin 3) :=
          (((ha.component j).along hV).along hV) x t
        have hA (V : Full → Full) (hV : CopyAngularInvariance.Invariant θ V) := (hp.along hV) x t
        fin_cases i <;> simp only [graphResidual, LinearWaveResidual.realTransport,
          LinearWaveResidual.realFrameLaplacian, LinearWaveResidual.realAngularGenerator,
          cylindricalLaplacian, Matrix.cons_val_zero, Matrix.cons_val_one,
          hR x t, ha x t, hB Vr hr, hB Vθ hD, hB Vz hz, hB Vt ht,
          hC Vr hr, hC Vθ hD, hC Vz hz,
          hA Vr hr, hA Vθ hD, hA Vz hz]) (0, (1 : ℝ)) (ChartScales.Q n ^ F.data.h)
      ScaledGraph.radius (PhysicalResidualTZ.graphRadialTZ G) PhysicalResidualTZ.graphAngularTZ
      (PhysicalResidualTZ.graphAxialTZ G) (PhysicalResidualTZ.graphTemporalTZ G)
      (baseComponents c n) (basePressure H v upper B n) hr (show CopyAngularInvariance.Invariant (0, (1 : ℝ)) (PhysicalResidualTZ.graphRadialTZ G) by
          intro y t
          simp) (fun _ _ => rfl : CopyAngularInvariance.Invariant (0, (1 : ℝ)) PhysicalResidualTZ.graphAngularTZ) (fun _ _ => rfl : CopyAngularInvariance.Invariant (0, (1 : ℝ)) (PhysicalResidualTZ.graphAxialTZ G)) (fun _ _ => rfl : CopyAngularInvariance.Invariant (0, (1 : ℝ)) (PhysicalResidualTZ.graphTemporalTZ G)) ha hp i) (x, 0) theta
  simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add] at he
  change _ = _ at he
  rw [(fixed_base_residual H v upper B (fun _ => 0) n (x := (x, theta)) ⟨hR, hT⟩ i), (fixed_base_residual H v upper B (fun _ => 0) n (x := (x, 0)) ⟨hR, hT⟩ i)] at he
  exact add_left_cancel he


end Actual

end NavierStokes.ActualBaseResidual
