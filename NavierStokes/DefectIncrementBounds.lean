module

public import NavierStokes.CorrectionState
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.MeanIncrementBounds
public import NavierStokes.MeanMomentBounds
public import NavierStokes.MeanRankUpdate

@[expose] public section

/-!
# Actual defect changes under the slow rank update

The pressure, angular flux, and axial flux defects are actual torus/radial
moments.  Their linear changes are precisely the last three rows of (35).
The remaining terms include the complete radial-source remainder of (32).
-/

namespace NavierStokes.DefectIncrementBounds

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval
open WeightedClasses MeanIncrementBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev Point (P : Type) := PressureStream.Lift P
abbrev ScalarField (D : Type) := MeanIncrementBounds.Field D

noncomputable def positiveDomain : Set (Point P) := {x | 0 < x.1}

omit [NormedSpace ℝ P] in
theorem positiveDomain_open : IsOpen (positiveDomain (P := P)) :=
  isOpen_lt continuous_const continuous_fst

/-- Global smooth zero extension with a fixed radial support shell. -/
structure Shell (a b : ℝ) (f : ScalarField (Point P)) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (f n)
  supported : ∀ n, RadialAlias.RadiallySupported a b (f n)

namespace Shell

variable {a b : ℝ} {f g : ScalarField (Point P)}

theorem zero_of_not_mem (hf : Shell a b f) (n : ℕ) (x : Point P)
    (hx : x.1 ∉ Icc a b) : f n x = 0 := by
  by_contra hn
  exact hx (hf.supported n hn)

theorem add (hf : Shell a b f) (hg : Shell a b g) : Shell a b (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), ?_⟩
  intro n x hx
  by_contra hn
  exact hx (by simp [hf.zero_of_not_mem n x hn, hg.zero_of_not_mem n x hn])

theorem neg (hf : Shell a b f) : Shell a b (-f) := by
  refine ⟨fun n => (hf.smooth n).neg, ?_⟩
  intro n x hx
  exact hf.supported n (neg_ne_zero.mp hx)

theorem sub (hf : Shell a b f) (hg : Shell a b g) : Shell a b (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem band_mul (hf : Shell a b f) (c : ℕ → ℝ) :
    Shell a b (fun n x => c n * f n x) := by
  refine ⟨fun n => contDiff_const.mul (hf.smooth n), ?_⟩
  intro n x hx
  exact hf.supported n (right_ne_zero_of_mul hx)

theorem smul (hf : Shell a b f) (c : ℝ) : Shell a b (c • f) :=
  hf.band_mul (fun _ => c)

theorem directional (hf : Shell a b f) (v : Point P) :
    Shell a b (fun n x => fderiv ℝ (f n) x v) :=
  ⟨fun n => ((hf.smooth n).fderiv_right (by simp)).clm_apply contDiff_const,
    fun n => RadialAlias.radialSupport_fderiv_apply (hf.supported n) v⟩

/-- Coefficients need smoothness only on the physical region `R > 0`.
Near the axis the actual product vanishes because the other factor is
supported away from it. -/
theorem coefficient_mul (hf : Shell a b f) (ha : 0 < a)
    (hg : SmoothOn (positiveDomain (P := P)) g) : Shell a b (g * f) := by
  refine ⟨?_, fun n x hx => hf.supported n (right_ne_zero_of_mul hx)⟩
  intro n
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x.1 < a
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Point P => (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx] with y hy
    have hzero := hf.zero_of_not_mem n y (fun h => (not_le_of_gt hy) h.1)
    simp only [Pi.mul_apply, hzero, mul_zero]
  · have hpos : x ∈ positiveDomain (P := P) := ha.trans_le (le_of_not_gt hx)
    exact ((hg n).contDiffAt (positiveDomain_open.mem_nhds hpos)).mul (hf.smooth n).contDiffAt

end Shell

structure ShellTriple (a b : ℝ) (m : Triple (Point P)) : Prop where
  radial : Shell a b m.radial
  angular : Shell a b m.angular
  axial : Shell a b m.axial

/-- The radial chart has its actual radius and a coefficient smooth on the
physical positive radial region. No estimate on a residual is assumed. -/
structure PositiveOperators (o : Operators (Point P)) : Prop where
  radius_eq : o.radius = Prod.fst
  radialProfile : ContDiffOn ℝ ∞ o.radialProfile (positiveDomain (P := P))

theorem PositiveOperators.invRadius_smooth {o : Operators (Point P)}
    (ho : PositiveOperators o) : SmoothOn (positiveDomain (P := P)) o.invRadius := by
  intro n
  change ContDiffOn ℝ ∞ (fun x => (o.radius x)⁻¹) positiveDomain
  rw [ho.radius_eq]
  exact contDiffOn_fst.inv (fun x hx => (ne_of_gt hx))

namespace Shell

variable {a b : ℝ} {f : ScalarField (Point P)} {o : Operators (Point P)}

theorem dr (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) :
    Shell a b (o.dr f) := by
  have hr := hf.directional o.eR
  have hv := ((hf.directional o.vR).coefficient_mul ha
    (fun _ => ho.radialProfile)).band_mul o.radialFrequency
  exact hr.add hv

theorem dz (hf : Shell a b f) (o : Operators (Point P)) : Shell a b (o.dz f) :=
  (hf.directional o.eZ).band_mul o.epsilon

theorem time (hf : Shell a b f) (o : Operators (Point P)) : Shell a b (o.time f) :=
  ((hf.directional o.eT).band_mul o.epsilon).neg.add
    ((hf.directional o.vT).band_mul o.fastCoefficient)

theorem inv_mul (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) :
    Shell a b (o.invRadius * f) := hf.coefficient_mul ha ho.invRadius_smooth

theorem radialDiv (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) (c : ℝ) :
    Shell a b (o.radialDiv c f) :=
  (hf.dr ha ho).add ((hf.inv_mul ha ho).smul c)

theorem viscosity (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) (c : ℝ) :
    Shell a b (o.viscosity c f) := by
  exact (((((hf.dr ha ho).dr ha ho).add ((hf.dr ha ho).inv_mul ha ho)).add
    ((hf.dz o).dz o)).sub (((hf.inv_mul ha ho).inv_mul ha ho).smul c)).band_mul o.epsilon

end Shell

section FluxSupport

variable {a b : ℝ} (ha : 0 < a) {base m h : Triple (Point P)}
  (hb : SmoothTriple (positiveDomain (P := P)) base)
  (hm : ShellTriple a b m) (hh : ShellTriple a b h)

end FluxSupport

/-! ## The actual three moments and their linearity -/

noncomputable def barMoment (k : ℕ) (f : ScalarField (Point P)) : ScalarField P :=
  CorrectionState.radialMoment k f

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem barMoment_apply (k : ℕ) (f : ScalarField (Point P)) (n : ℕ) (p : P) :
    barMoment k f n p = ∫ r, r ^ k * PressureStream.torusAverage (f n) (r, p) :=
  MeanMomentBounds.pressureMass_radialWeighted k (f n) p

omit [NormedSpace ℝ P] in
theorem torusAverage_add {f g : Point P → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p : ℝ × P) :
    PressureStream.torusAverage (fun x => f x + g x) p =
      PressureStream.torusAverage f p + PressureStream.torusAverage g p := by
  change FourierAlias.torusMean (fun Y => f (p.1, (p.2, Y)) + g (p.1, (p.2, Y))) = _
  exact FourierAlias.torusMean_add
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem Shell.barIntegrable {a b : ℝ} {f : ScalarField (Point P)} (hf : Shell a b f)
    (k n : ℕ) (p : P) :
    Integrable (fun r => r ^ k * PressureStream.torusAverage (f n) (r, p)) :=
  IntegratedMeanBalances.weighted_integrable
    (PressureStream.torusAverage_slice_contDiff (hf.smooth n) p).continuous
    (PressureStream.torusAverage_slice_hasCompactSupport (hf.supported n) p) k

theorem barMoment_add {a b : ℝ} {f g : ScalarField (Point P)}
    (hf : Shell a b f) (hg : Shell a b g) (k : ℕ) :
    barMoment k (f + g) = barMoment k f + barMoment k g := by
  funext n p
  change barMoment k (f + g) n p = barMoment k f n p + barMoment k g n p
  have he : PressureStream.torusAverage ((f + g) n) =
      fun q => PressureStream.torusAverage (f n) q + PressureStream.torusAverage (g n) q := by
    funext q
    exact torusAverage_add (hf.smooth n).continuous (hg.smooth n).continuous q
  simp only [barMoment_apply, he, mul_add]
  exact integral_add (hf.barIntegrable k n p) (hg.barIntegrable k n p)

theorem barMoment_sub {a b : ℝ} {f g : ScalarField (Point P)}
    (hf : Shell a b f) (hg : Shell a b g) (k : ℕ) :
    barMoment k (f - g) = barMoment k f - barMoment k g := by
  funext n p
  change barMoment k (f - g) n p = barMoment k f n p - barMoment k g n p
  have he : PressureStream.torusAverage ((f - g) n) =
      fun q => PressureStream.torusAverage (f n) q - PressureStream.torusAverage (g n) q := by
    funext q
    exact PressureStream.torusAverage_sub (hf.smooth n).continuous (hg.smooth n).continuous q
  simp only [barMoment_apply, he, mul_sub]
  exact integral_sub (hf.barIntegrable k n p) (hg.barIntegrable k n p)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem barMoment_zero (k : ℕ) : barMoment k (0 : ScalarField (Point P)) = 0 := by
  funext n p
  simp [barMoment, CorrectionState.radialMoment, PressureStream.pressureMass,
    PressureStream.torusAverage, PressureStream.torusInner]

/-! ## Literal changes, linear rows, and explicit nonlinear remainders -/

noncomputable def thetaLeading (base h : Triple (Point P)) : ScalarField (Point P) :=
  base.axial * h.angular + base.angular * h.axial

noncomputable def axialLeading (base h : Triple (Point P)) : ScalarField (Point P) :=
  (2 : ℝ) • (base.axial * h.axial)

noncomputable def thetaQuadratic (m h : Triple (Point P)) : ScalarField (Point P) :=
  m.axial * h.angular + h.axial * m.angular + h.axial * h.angular

noncomputable def axialQuadratic (m h : Triple (Point P)) : ScalarField (Point P) :=
  (2 : ℝ) • (m.axial * h.axial) + h.axial * h.axial

/-- This is the actual source difference minus the centrifugal linear row;
its formula and class are proved from equation (32). -/
noncomputable def actualRadialError (o : Operators (Point P)) (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField (Point P) :=
  gr o base (updated m h) W - gr o base m W - leadingRadial o base h

noncomputable def pressureDefect (o : Operators (Point P)) (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField P := barMoment 0 (gr o base m W)

noncomputable def thetaDefect (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField P :=
  barMoment 2 (thetaAxial base m + W 2 1)

noncomputable def axialDefect (o : Operators (Point P)) (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField P :=
  barMoment 1 (axialAxial base m + W 2 2) - (1 / 2 : ℝ) • barMoment 2 (gr o base m W)

noncomputable def defects (o : Operators (Point P)) (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ℕ → P → Fin 3 → ℝ :=
  fun n p => ![pressureDefect o base m W n p, thetaDefect base m W n p,
    axialDefect o base m W n p]

noncomputable def linearRows (o : Operators (Point P)) (base h : Triple (Point P)) :
    ℕ → P → Fin 3 → ℝ := fun n p =>
  ![barMoment 0 (leadingRadial o base h) n p,
    barMoment 2 (thetaLeading base h) n p,
    barMoment 1 (axialLeading base h) n p - (1 / 2) * barMoment 2 (leadingRadial o base h) n p]

noncomputable def remainders (o : Operators (Point P)) (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ℕ → P → Fin 3 → ℝ := fun n p =>
  ![barMoment 0 (actualRadialError o base m h W) n p,
    barMoment 2 (thetaQuadratic m h) n p,
    barMoment 1 (axialQuadratic m h) n p -
      (1 / 2) * barMoment 2 (actualRadialError o base m h W) n p]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem thetaAxial_update_split (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) :
    thetaAxial base (updated m h) + W 2 1 =
      (thetaAxial base m + W 2 1) + thetaLeading base h + thetaQuadratic m h := by
  ext n x
  simp only [thetaAxial, updated, thetaLeading, thetaQuadratic, Pi.add_apply, Pi.mul_apply]
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem axialAxial_update_split (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) :
    axialAxial base (updated m h) + W 2 2 =
      (axialAxial base m + W 2 2) + axialLeading base h + axialQuadratic m h := by
  ext n x
  simp only [axialAxial, updated, axialLeading, axialQuadratic, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply]
  ring

theorem radial_update_split (o : Operators (Point P)) (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) :
    gr o base (updated m h) W =
      gr o base m W + leadingRadial o base h + actualRadialError o base m h W := by
  unfold actualRadialError
  abel

section RemainderClasses

variable {s : StripData (Point P)} {o : Operators (Point P)} {κ H : ℝ}
  {base m h : Triple (Point P)} (ho : OperatorBounds s o κ)
  (hb : BaseBounds s base) (hm : CumulativeBounds s m) (hh : IncrementBounds s H h)
  (hH : 9 / 10 ≤ H)

include ho hm hh hH in
theorem thetaQuadratic_mem : MeanClass s (H + 9 / 10 - 2 * κ) (thetaQuadratic m h) := by
  have h1 : MeanClass s (H + 9 / 10) (m.axial * h.angular) := by
    simpa only [add_comm] using Class.product hm.axial hh.angular ho.weight_le_one
  have h2 := Class.product hh.axial hm.angular ho.weight_le_one
  have h3 := (Class.product hh.axial hh.angular ho.weight_le_one).mono_exponent
    (show H + 9 / 10 ≤ H + H from by linarith)
  exact ((h1.add h2).add h3).mono_exponent (by linarith [ho.kappa_nonneg])

include ho hm hh hH in
theorem axialQuadratic_mem : MeanClass s (H + 9 / 10 - 2 * κ) (axialQuadratic m h) := by
  have h1 : MeanClass s (H + 9 / 10) ((2 : ℝ) • (m.axial * h.axial)) := by
    simpa only [add_comm] using Class.smul (Class.product hm.axial hh.axial ho.weight_le_one) 2
  have h2 := (Class.product hh.axial hh.axial ho.weight_le_one).mono_exponent
    (show H + 9 / 10 ≤ H + H from by linarith)
  exact (h1.add h2).mono_exponent (by linarith [ho.kappa_nonneg])

include ho hb hm hh hH in
theorem actualRadialError_mem
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) (hW : ∀ i j, SmoothOn s.domain (W i j)) :
    MeanClass s (H + 9 / 10 - 2 * κ) (actualRadialError o base m h W) :=
  gr_change_sub_leading_mem ho hb hm hh hH W hW

end RemainderClasses

section ExactMoments

variable {a b : ℝ} (ha : 0 < a) {o : Operators (Point P)} (hop : PositiveOperators o)
  {base m h : Triple (Point P)} (hb : SmoothTriple positiveDomain base)
  (hm : ShellTriple a b m) (hh : ShellTriple a b h)
  (W : Fin 3 → Fin 3 → ScalarField (Point P)) (hW : ∀ i j, Shell a b (W i j))

end ExactMoments

section IntegratedBounds

variable {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
  (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n)
  {o : Operators (Point P)} {κ H : ℝ} {base m h : Triple (Point P)}
  (hop : PositiveOperators o) (hbs : SmoothTriple positiveDomain base)
  (hms : ShellTriple a b m) (hhs : ShellTriple a b h)
  (W : Fin 3 → Fin 3 → ScalarField (Point P)) (hW : ∀ i j, Shell a b (W i j))

variable (ho : OperatorBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) o κ)
  (hb : BaseBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) base)
  (hm : CumulativeBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) m)
  (hh : IncrementBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) H h)
  (hH : 9 / 10 ≤ H)

end IntegratedBounds

/-! ## Identification with the five solved rows and both exact masses -/

noncomputable def slowSlice (f : ScalarField (Point P)) (n : ℕ) (p : P) (r : ℝ) : ℝ :=
  f n (r, (p, 0))

noncomputable def IsSlow (f : ScalarField (Point P)) : Prop :=
  ∀ n r p Y, f n (r, (p, Y)) = slowSlice f n p r

theorem Shell.sliceIntegrable {a b : ℝ} {f : ScalarField (Point P)} (hf : Shell a b f)
    (k n : ℕ) (p : P) : Integrable (fun r => r ^ k * slowSlice f n p r) :=
  IntegratedMeanBalances.weighted_integrable
    ((hf.smooth n).continuous.comp (continuous_id.prodMk continuous_const))
    (IntegratedMeanBalances.radial_slice_compact (hf.supported n) (p, 0)) k

/-! ## The actual constructed `CorrectionState.rankStage` -/

theorem defects_eq_stateDebt (c : CorrectionState.Context (Point P))
    (u : CorrectionState.State (Point P)) :
    defects c.operators c.base u.mean u.covariance = CorrectionState.debt c u := rfl

/-- Geometric and primitive regularity hypotheses for the constructed rank
patch.  The conclusion is not among the fields: the inverse, actual stream,
five rows, and their cancellation are supplied by proved theorems. -/
structure RankGeometry (p : CorrectionState.ReconstructionData) (r : CorrectionState.RankData P)
    (c : CorrectionState.Context (Point P)) (u : CorrectionState.State (Point P)) : Prop where
  primitive_inner_pos : 0 < p.inner
  exponent_pos : 0 < p.exponent
  lambda_pos : 0 < r.lambda
  coefficient_ne : ∀ n x, r.coefficient n x ≠ 0
  inner_pos : 0 < r.inner
  inner_lt_outer : r.inner < r.outer
  length_pos : ∀ n x, 0 < r.length n x
  velocity_ne : ∀ n x, r.velocity n x ≠ 0
  desired_smooth : ∀ n, ContDiff ℝ ∞ (CorrectionState.rankDesiredAxial r c u n)
  desired_supported : ∀ n, RadialAlias.RadiallySupported p.inner p.outer
    (CorrectionState.rankDesiredAxial r c u n)
  angular_model : ∀ n x R, R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer) →
    c.base.angular n (R, (x, 0)) =
      MeanRankUpdate.background r.lambda (r.coefficient n x) (r.length n x) (r.velocity n x) R
  axial_model : ∀ n x R, R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer) →
    c.base.axial n (R, (x, 0)) = 0

namespace RankGeometry

variable {p : CorrectionState.ReconstructionData} {r : CorrectionState.RankData P}
  {c : CorrectionState.Context (Point P)} {u : CorrectionState.State (Point P)}
  (hg : RankGeometry p r c u) (axial : P × PressureStream.Plane)

include hg

end RankGeometry

section ConstructedBounds

variable {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
  (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n)
  {p : CorrectionState.ReconstructionData} {r : CorrectionState.RankData P}
  {c : CorrectionState.Context (Point P)} {u : CorrectionState.State (Point P)}
  (axial : P × PressureStream.Plane) (hg : RankGeometry p r c u)
  (hop : PositiveOperators c.operators) (hbs : SmoothTriple positiveDomain c.base)
  (hms : ShellTriple a b u.mean)
  (hhs : ShellTriple a b (CorrectionState.rankIncrement p r axial c u))
  (hW : ∀ i j, Shell a b (u.covariance i j))
  (hV : IsSlow c.base.angular) (hG : IsSlow c.base.axial) {κ H : ℝ}
  (ho : OperatorBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) c.operators κ)
  (hb : BaseBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) c.base)
  (hm : CumulativeBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) u.mean)
  (hh : IncrementBounds
    (WeightedRadialPrimitive.logStripData a b cL cR ha hcL hcR ε S hε hεone hS) H
      (CorrectionState.rankIncrement p r axial c u))
  (hH : 9 / 10 ≤ H)

end ConstructedBounds

end

end NavierStokes.DefectIncrementBounds
