module

public import NavierStokes.WaveInteractionBounds
public import NavierStokes.CorrectionState
public import Aesop.BuiltinRules
public import Init.BinderPredicates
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
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
open Matrix

@[expose] public section

/-!
# Exact angular averages of the lifted correction residual

Angular integration is over the actual circle variable. All differentiation
uses Fréchet derivatives on an open lifted strip; the graph operators are
instantiated from `CorrectionState.Context.operators`.
-/

namespace NavierStokes.LiftedMeanResidual

noncomputable section

open Set Filter MeasureTheory HarmonicCalculus
open scoped ContDiff Topology BigOperators

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def cylinder (U : Set D) : Set (D × ℝ) := U ×ˢ univ

omit [NormedSpace ℝ D] in
theorem cylinder_open {U : Set D} (hU : IsOpen U) : IsOpen (cylinder U) :=
  hU.prod isOpen_univ

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem continuous_slice {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : ContinuousOn f (cylinder U)) {x} (hx : x ∈ U) :
    Continuous (fun θ => f (x, θ)) := by
  apply continuous_iff_continuousAt.2
  intro θ
  exact ((hf (x, θ) ⟨hx, mem_univ θ⟩).continuousAt
    ((cylinder_open hU).mem_nhds ⟨hx, mem_univ θ⟩)).comp
    (continuous_const.prodMk continuous_id).continuousAt

theorem constant_mul_continuous c {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (c * f ·) := continuous_const.mul hf

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem uniform_local_bound {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : ContinuousOn f (cylinder U)) {x} (hx : x ∈ U) a b :
    ∃ η > 0, ∃ C, Metric.ball x η ⊆ U ∧
      ∀ y ∈ Metric.ball x η, ∀ θ ∈ uIcc a b, ‖f (y, θ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (continuous_slice hU hf hx).continuousOn
  let W : Set (D × ℝ) := cylinder U ∩ {p | ‖f p‖ < C + 1}
  obtain ⟨V, Wθ, hV, _, hxV, hθW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc (hf.norm.isOpen_inter_preimage (cylinder_open hU) isOpen_Iio : IsOpen W) (show ({x} : Set D) ×ˢ uIcc a b ⊆ W by
        rintro ⟨y, θ⟩ ⟨hy, hθ⟩
        simp at hy
        subst y
        exact ⟨⟨hx, mem_univ θ⟩, lt_of_le_of_lt (hC θ hθ) (lt_add_one C)⟩)
  obtain ⟨η, hη, hA⟩ := Metric.mem_nhds_iff.1
    ((hV.inter hU).mem_nhds ⟨hxV (mem_singleton x), hx⟩)
  refine ⟨η, hη, C + 1, fun y hy => (hA hy).2, ?_⟩
  intro y hy θ hθ
  exact (hVW ⟨(hA hy).1, hθW hθ⟩).2.le

theorem parameterDerivative_smooth {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) :
    ContDiffOn ℝ ∞ (TransportPrimitive.parameterDerivative f) (cylinder U) :=
  (hf.fderiv_of_isOpen (cylinder_open hU) (by simp)).clm_comp contDiffOn_const

theorem parameter_hasFDerivAt {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) {x} (hx : x ∈ U) θ :
    HasFDerivAt (fun y => f (y, θ)) (TransportPrimitive.parameterDerivative f (x, θ)) x := (((hf.contDiffAt ((cylinder_open hU).mem_nhds ⟨hx, mem_univ θ⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)))

theorem parameterIntegral_hasFDerivAt {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) a b {x} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ θ in a..b, f (y, θ))
      (∫ θ in a..b, TransportPrimitive.parameterDerivative f (x, θ)) x := by
  have hdf := (parameterDerivative_smooth hU hf).continuousOn
  obtain ⟨η, hη, C, hA, hC⟩ := uniform_local_bound hU hdf hx a b
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y θ => TransportPrimitive.parameterDerivative f (y, θ)) (bound := fun _ => C)
    (Metric.ball_mem_nhds x hη)
  · filter_upwards [hU.mem_nhds hx] with y hy
    apply (continuous_slice hU hf.continuousOn hy).aestronglyMeasurable
  · exact (continuous_slice hU hf.continuousOn hx).intervalIntegrable a b
  · apply (continuous_slice hU hdf hx).aestronglyMeasurable
  · grind [Eventually.of_forall, uIoc_subset_uIcc]
  · exact intervalIntegrable_const
  · grind [Eventually.of_forall, parameter_hasFDerivAt]

theorem parameterIntegral_smooth_nat {U} (hU : IsOpen U) (m : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : D × ℝ → E}, ContDiffOn ℝ ∞ f (cylinder U) → ∀ a b,
      ContDiffOn ℝ (m : ℕ∞) (fun x => ∫ θ in a..b, f (x, θ)) U := by
  induction m with
  | zero =>
    intro E _ _ _ f hf a b
    apply contDiffOn_zero.2
    intro x hx
    apply (parameterIntegral_hasFDerivAt hU hf a b hx).continuousAt.continuousWithinAt
  | succ m ih =>
    intro E _ _ _ f hf a b
    rw [show (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by simp]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
    refine ⟨fun x hx => (parameterIntegral_hasFDerivAt hU hf a b hx).differentiableAt.differentiableWithinAt,
      (by simp), ?_⟩
    exact (ih (parameterDerivative_smooth hU hf) a b).congr
      (fun x hx => (parameterIntegral_hasFDerivAt hU hf a b hx).fderiv)

theorem parameterIntegral_smooth [CompleteSpace E] {U} (hU : IsOpen U)
    {f : D × ℝ → E} (hf : ContDiffOn ℝ ∞ f (cylinder U)) a b :
    ContDiffOn ℝ ∞ (fun x => ∫ θ in a..b, f (x, θ)) U := contDiffOn_infty.2 (parameterIntegral_smooth_nat hU · hf a b)

noncomputable def period : ℝ := 2 * Real.pi

noncomputable def avg (f : D × ℝ → ℝ) (x : D) : ℝ :=
  (∫ θ in (0 : ℝ)..period, f (x, θ)) / period

noncomputable def liftDirection (V : D → D) (p : D × ℝ) : D × ℝ := (V p.1, 0)

noncomputable def angularDirection (_p : D × ℝ) : D × ℝ := (0, 1)

noncomputable def liftScalar (f : D → ℝ) (p : D × ℝ) : ℝ := f p.1

theorem liftDirection_smooth {U} {V : D → D} (hV : ContDiffOn ℝ ∞ V U) :
    ContDiffOn ℝ ∞ (liftDirection V) (cylinder U) :=
  (hV.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_const

theorem liftScalar_smooth {U} {f : D → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (liftScalar f) (cylinder U) :=
  hf.comp contDiffOn_fst (fun _ h => h.1)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_lift (f : D → ℝ) : avg (liftScalar f) = f := by
  funext x
  have period_ne : period ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  simp [avg, liftScalar, period_ne]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_add {f g} {x : D}
    (hf : Continuous (fun θ => f (x, θ))) (hg : Continuous (fun θ => g (x, θ))) :
    avg (fun p => f p + g p) x = avg f x + avg g x := by
  rw [avg, intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), add_div]
  rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_sub {f g} {x : D}
    (hf : Continuous (fun θ => f (x, θ))) (hg : Continuous (fun θ => g (x, θ))) :
    avg (fun p => f p - g p) x = avg f x - avg g x := by
  rw [avg, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), sub_div]
  rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_mul_left (a : D → ℝ) f x :
    avg (fun p => a p.1 * f p) x = a x * avg f x := by
  simp [avg, intervalIntegral.integral_const_mul]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_mul_right f (a : D → ℝ) x :
    avg (fun p => f p * a p.1) x = avg f x * a x := by
  simp [avg, intervalIntegral.integral_mul_const]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_congr {U} {f g} (hfg : EqOn f g (cylinder U))
    {x : D} (hx : x ∈ U) : avg f x = avg g x := by
  unfold avg
  congr 1
  exact intervalIntegral.integral_congr (fun θ _ => hfg ⟨hx, mem_univ θ⟩)

theorem along_avg {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) V {x : D} (hx : x ∈ U) :
    along V (avg f) x = avg (along (liftDirection V) f) x := by
  unfold along avg
  simp [div_eq_mul_inv]
  rw [((parameterIntegral_hasFDerivAt hU hf 0 period hx).mul_const period⁻¹).fderiv]
  simp [_root_.smul_apply, smul_eq_mul]
  rw [mul_comm period⁻¹]
  congr 1
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · exact (continuous_slice hU (parameterDerivative_smooth hU hf).continuousOn hx).intervalIntegrable _ _

theorem avg_along_twice {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) {V} (hV : ContDiffOn ℝ ∞ V U)
    {x : D} (hx : x ∈ U) :
    avg (along (liftDirection V) (along (liftDirection V) f)) x =
      along V (along V (avg f)) x := by
  rw [← along_avg hU (contDiffOn_along (cylinder_open hU) (liftDirection_smooth hV) hf) V hx]
  exact along_congr hU (fun y hy => (along_avg hU hf V hy).symm) hx

def PeriodicOn (U : Set D) (f : D × ℝ → E) : Prop :=
  ∀ x ∈ U, ∀ θ, f (x, θ + period) = f (x, θ)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem PeriodicOn.add {U} {f g : D × ℝ → E}
    (hf : PeriodicOn U f) (hg : PeriodicOn U g) : PeriodicOn U (fun p => f p + g p) := by
  intro x hx θ
  dsimp
  rw [hf x hx θ, hg x hx θ]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem PeriodicOn.mul {U} {f g : D × ℝ → ℝ}
    (hf : PeriodicOn U f) (hg : PeriodicOn U g) : PeriodicOn U (fun p => f p * g p) := by
  intro x hx θ
  dsimp
  rw [hf x hx θ, hg x hx θ]

theorem PeriodicOn.theta {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : PeriodicOn U f) : PeriodicOn U (along angularDirection f) := by
  intro x hx θ
  have hd := (show (fun p => f (p + (0, period))) =ᶠ[𝓝 (x, θ)] f by
      filter_upwards [(cylinder_open hU).mem_nhds ⟨hx, mem_univ θ⟩] with p hp
      change f (p.1 + 0, p.2 + period) = f (p.1, p.2)
      simpa [add_zero] using hf p.1 hp.1 p.2).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  change fderiv ℝ f (x + 0, θ + period) = fderiv ℝ f (x, θ) at hd
  simp [add_zero] at hd
  exact congrArg (fun L => L (0, 1)) hd

theorem hasDerivAt_theta {U} (hU : IsOpen U) {f : D × ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) {x} (hx : x ∈ U) θ :
    HasDerivAt (fun a => f (x, a)) (along angularDirection f (x, θ)) θ := (((hf.contDiffAt ((cylinder_open hU).mem_nhds ⟨hx, mem_univ θ⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)))

theorem avg_theta_zero {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) (hp : PeriodicOn U f)
    {x : D} (hx : x ∈ U) : avg (along angularDirection f) x = 0 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_theta hU hf hx θ)
    ((continuous_slice hU (contDiffOn_along (cylinder_open hU) contDiffOn_const hf : ContDiffOn ℝ ∞ (along angularDirection f) (cylinder U)).continuousOn hx).intervalIntegrable 0 period)
  rw [(show f (x, period) = f (x, 0) by simpa using hp x hx 0), sub_self] at hi
  simp [avg, hi, zero_div]

theorem avg_theta_twice_zero {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) (hp : PeriodicOn U f)
    {x : D} (hx : x ∈ U) : avg (along angularDirection (along angularDirection f)) x = 0 :=
  avg_theta_zero hU (contDiffOn_along (cylinder_open hU) contDiffOn_const hf) (hp.theta hU) hx

theorem along_lift {f} {x} (hf : DifferentiableAt ℝ f x)
    (V : D → D) θ :
    along (liftDirection V) (liftScalar f) (x, θ) = along V f x := by
  unfold along liftScalar
  have hd : HasFDerivAt (fun p => f p.1)
      ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ D ℝ)) (x, θ) :=
    hf.hasFDerivAt.comp (x, θ) hasFDerivAt_fst
  rw [hd.fderiv]
  rfl

theorem theta_lift_zero {f} {x : D} (hf : DifferentiableAt ℝ f x) θ :
    along angularDirection (liftScalar f) (x, θ) = 0 := by
  unfold along liftScalar
  have hd : HasFDerivAt (fun p => f p.1)
      ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ D ℝ)) (x, θ) :=
    hf.hasFDerivAt.comp (x, θ) hasFDerivAt_fst
  rw [hd.fderiv]
  change fderiv ℝ f x 0 = 0
  exact map_zero _

noncomputable def radialVector (o : MeanIncrementBounds.Operators D) (n : ℕ) (x : D) : D :=
  o.eR + (o.radialFrequency n * o.radialProfile x) • o.vR

noncomputable def axialVector (o : MeanIncrementBounds.Operators D) (n : ℕ) (_x : D) : D :=
  o.epsilon n • o.eZ

noncomputable def temporalVector (o : MeanIncrementBounds.Operators D) (n : ℕ) (_x : D) : D :=
  o.fastCoefficient n • o.vT - o.epsilon n • o.eT

noncomputable def radialDirection (c : CorrectionState.Context D) (n : ℕ) : D × ℝ → D × ℝ :=
  liftDirection (radialVector c.operators n)

noncomputable def axialDirection (c : CorrectionState.Context D) (n : ℕ) : D × ℝ → D × ℝ :=
  liftDirection (axialVector c.operators n)

noncomputable def timeDirection (c : CorrectionState.Context D) (n : ℕ) : D × ℝ → D × ℝ :=
  liftDirection (temporalVector c.operators n)

noncomputable def complexBase (c : CorrectionState.Context D) (n : ℕ) (x : D × ℝ) : ComplexVector :=
  ![(c.base.radial n x.1 : ℂ), (c.base.angular n x.1 : ℂ), (c.base.axial n x.1 : ℂ)]

noncomputable def complexPerturbation (u : CorrectionState.State D) (n : ℕ) (x : D × ℝ) : ComplexVector :=
  ![(u.mean.radial n x.1 + u.oscillation n x 0 : ℝ),
    (u.mean.angular n x.1 + u.oscillation n x 1 : ℝ),
    (u.mean.axial n x.1 + u.oscillation n x 2 : ℝ)]

noncomputable def complexPressure (u : CorrectionState.State D) (n : ℕ) (x : D × ℝ) : ℂ :=
  (u.totalPressureIncrement n x : ℝ)

noncomputable def virtualDivergence (c : CorrectionState.Context D) (n : ℕ) (x : D × ℝ) : Fin 3 → ℝ :=
  ![0, -(c.operators.radialDiv 2 c.virtualTheta n x.1),
    -(c.operators.radialDiv 1 c.virtualAxial n x.1)]

noncomputable def nonlinearResidual (ε : ℝ) (R : (D × ℝ) → ℝ)
    (Vr Vθ Vz Vt : D × ℝ → D × ℝ) (B a : D × ℝ → ComplexVector)
    (p : D × ℝ → ℂ) (x : D × ℝ) : ComplexVector :=
  LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B a p x +
    LinearWaveResidual.transport R Vr Vθ Vz a a x

noncomputable def fullResidual (c : CorrectionState.Context D) (u : CorrectionState.State D) :
    CorrectionState.Oscillation D := fun n x i =>
  (nonlinearResidual (c.operators.epsilon n) (fun y => c.operators.radius y.1)
    (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
    (complexBase c n) (complexPerturbation u n) (complexPressure u n) x i).re +
      virtualDivergence c n x i + u.errors.base n x i

noncomputable def fullGoodResidual (c : CorrectionState.Context D) (u : CorrectionState.State D) :
    CorrectionState.Oscillation D := fullResidual c u - u.errors.total

noncomputable def angularMeanVector (f : CorrectionState.Oscillation D) : CorrectionState.MeanVector D :=
  fun n x i => CorrectionState.angularAverage (fun k p => f k p i) n x

noncomputable def realDivergence (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (a : D × ℝ → Fin 3 → ℝ) (p : D × ℝ) : ℝ :=
  along Vr (a · 0) p + a p 0 / R p +
    along Vθ (a · 1) p / R p + along Vz (a · 2) p

noncomputable def quadraticFlux (B a : D × ℝ → Fin 3 → ℝ) (i j : Fin 3) (p : D × ℝ) : ℝ :=
  B p i * a p j + a p i * B p j + a p i * a p j

noncomputable def advectionIncrement (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (B a : D × ℝ → Fin 3 → ℝ) (p : D × ℝ) : Fin 3 → ℝ :=
  LinearWaveResidual.realTransport R Vr Vθ Vz B a p +
    LinearWaveResidual.realTransport R Vr Vθ Vz a B p +
    LinearWaveResidual.realTransport R Vr Vθ Vz a a p

noncomputable def conservativeFlux (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (J : Fin 3 → Fin 3 → D × ℝ → ℝ) (p : D × ℝ) : Fin 3 → ℝ :=
  ![along Vr (J 0 0) p + J 0 0 p / R p + along Vθ (J 1 0) p / R p +
      along Vz (J 2 0) p - J 1 1 p / R p,
    along Vr (J 0 1) p + 2 * J 0 1 p / R p + along Vθ (J 1 1) p / R p +
      along Vz (J 2 1) p,
    along Vr (J 0 2) p + J 0 2 p / R p + along Vθ (J 1 2) p / R p +
      along Vz (J 2 2) p]

attribute [local simp] LinearWaveResidual.realAngularGenerator

theorem advectionIncrement_eq_conservative R Vr Vθ Vz
    {B a} {p : D × ℝ}
    (hB : ∀ i, DifferentiableAt ℝ (B · i) p)
    (ha : ∀ i, DifferentiableAt ℝ (a · i) p)
    (hBd : realDivergence R Vr Vθ Vz B p = 0)
    (had : realDivergence R Vr Vθ Vz a p = 0) :
    advectionIncrement R Vr Vθ Vz B a p = conservativeFlux R Vr Vθ Vz (quadraticFlux B a) p := by
  funext i
  rw [(fun R (Vr Vθ Vz : D × ℝ → D × ℝ)
      {B a : D × ℝ → Fin 3 → ℝ} {p : D × ℝ}
      (hB : ∀ i, DifferentiableAt ℝ (B · i) p)
      (ha : ∀ i, DifferentiableAt ℝ (a · i) p) i ↦ show advectionIncrement R Vr Vθ Vz B a p i =
        conservativeFlux R Vr Vθ Vz (quadraticFlux B a) p i -
          realDivergence R Vr Vθ Vz B p * a p i -
          realDivergence R Vr Vθ Vz a p * (B p i + a p i) by
      fin_cases i <;>
        simp [advectionIncrement, LinearWaveResidual.realTransport,
          conservativeFlux, realDivergence, (fun V (j k : Fin 3) ↦ show along V (quadraticFlux B a j k) p =
            (along V (B · j) p * a p k + B p j * along V (a · k) p) +
            (along V (a · j) p * B p k + a p j * along V (B · k) p) +
            (along V (a · j) p * a p k + a p j * along V (a · k) p) by
              unfold quadraticFlux
              rw [along_add V (((hB j).fun_mul (ha k)).fun_add ((ha j).fun_mul (hB k))) ((ha j).fun_mul (ha k)),
                along_add V ((hB j).fun_mul (ha k)) ((ha j).fun_mul (hB k)),
                LinearWaveResidual.along_mul_real V (hB j) (ha k),
                LinearWaveResidual.along_mul_real V (ha j) (hB k),
                LinearWaveResidual.along_mul_real V (ha j) (ha k)]), quadraticFlux] <;> ring) R Vr Vθ Vz hB ha i, hBd, had]
  ring

structure Regular (U : Set D) (R : D → ℝ) (Vr Vz Vt : D → D) : Prop where
  isOpen : IsOpen U
  radius_smooth : ContDiffOn ℝ ∞ R U
  radius_ne : ∀ x ∈ U, R x ≠ 0
  radial_smooth : ContDiffOn ℝ ∞ Vr U
  axial_smooth : ContDiffOn ℝ ∞ Vz U
  time_smooth : ContDiffOn ℝ ∞ Vt U

theorem quadraticFlux_smooth {U} {B a : D × ℝ → Fin 3 → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (B · i) (cylinder U))
    (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) (cylinder U)) i j :
    ContDiffOn ℝ ∞ (quadraticFlux B a i j) (cylinder U) :=
  (((hB i).mul (ha j)).add ((ha i).mul (hB j))).add ((ha i).mul (ha j))

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_div f (a : D → ℝ) x :
    avg (fun p => f p / a p.1) x = avg f x / a x := by
  simpa [div_eq_mul_inv] using avg_mul_right f (fun y => (a y)⁻¹) x

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_const_mul c f (x : D) :
    avg (c * f ·) x = c * avg f x := avg_mul_left (fun _ => c) f x

noncomputable def meanConservativeFlux (R : D → ℝ) (Vr Vz : D → D)
    (J : Fin 3 → Fin 3 → D → ℝ) (x : D) : Fin 3 → ℝ :=
  ![along Vr (J 0 0) x + J 0 0 x / R x + along Vz (J 2 0) x - J 1 1 x / R x,
    along Vr (J 0 1) x + 2 * J 0 1 x / R x + along Vz (J 2 1) x,
    along Vr (J 0 2) x + J 0 2 x / R x + along Vz (J 2 2) x]

noncomputable def meanScalarLaplacian (R : D → ℝ) (Vr Vz : D → D) (f : D → ℝ) (x : D) : ℝ :=
  along Vr (along Vr f) x + (R x)⁻¹ * along Vr f x + along Vz (along Vz f) x

theorem avg_scalarLaplacian {U} {R} {Vr Vz Vt}
    (G : Regular U R Vr Vz Vt) {f}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) (hp : PeriodicOn U f)
    {x : D} (hx : x ∈ U) :
    avg (cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz) f) x =
      meanScalarLaplacian R Vr Vz (avg f) x := by
  have hVr := liftDirection_smooth G.radial_smooth
  have hVz := liftDirection_smooth G.axial_smooth
  have hr := contDiffOn_along (cylinder_open G.isOpen) hVr hf
  have hrc := continuous_slice G.isOpen hr.continuousOn hx
  have hA := continuous_slice G.isOpen
    (contDiffOn_along (cylinder_open G.isOpen) hVr hr).continuousOn hx
  have hθθc : Continuous (fun θ => along angularDirection (along angularDirection f) (x, θ)) :=
    continuous_slice G.isOpen
      (contDiffOn_along (cylinder_open G.isOpen) contDiffOn_const (contDiffOn_along (cylinder_open G.isOpen) contDiffOn_const hf : ContDiffOn ℝ ∞ (along angularDirection f) (cylinder U))).continuousOn hx
  change avg (fun p => along (liftDirection Vr) (along (liftDirection Vr) f) p +
    (R p.1)⁻¹ * along (liftDirection Vr) f p + (R p.1 ^ 2)⁻¹ *
      along angularDirection (along angularDirection f) p +
      along (liftDirection Vz) (along (liftDirection Vz) f) p) x = _
  rw [avg_add ((hA.add (constant_mul_continuous ((R x)⁻¹) hrc)).add
      (constant_mul_continuous ((R x ^ 2)⁻¹) hθθc)) (continuous_slice G.isOpen
          (contDiffOn_along (cylinder_open G.isOpen) hVz (contDiffOn_along (cylinder_open G.isOpen) hVz hf)).continuousOn hx),
    avg_add (hA.add (constant_mul_continuous ((R x)⁻¹) hrc))
      (constant_mul_continuous ((R x ^ 2)⁻¹) hθθc),
    avg_add hA (constant_mul_continuous ((R x)⁻¹) hrc),
    avg_mul_left (fun y => (R y)⁻¹) _ x, avg_mul_left (fun y => (R y ^ 2)⁻¹) _ x,
    avg_along_twice G.isOpen hf G.radial_smooth hx,
    avg_along_twice G.isOpen hf G.axial_smooth hx, avg_theta_twice_zero G.isOpen hf hp hx,
    ← along_avg G.isOpen hf Vr hx]
  simp [meanScalarLaplacian]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_neg f (x : D) : avg (-f ·) x = -avg f x := by simp [avg, intervalIntegral.integral_neg, neg_div]

theorem Regular.scalarLaplacian_smooth {U} {R} {Vr Vz Vt}
    (G : Regular U R Vr Vz Vt) {f : D × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (cylinder U)) :
    ContDiffOn ℝ ∞
      (cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz) f)
      (cylinder U) := by
  have hu := cylinder_open G.isOpen
  have hVr := liftDirection_smooth G.radial_smooth
  have hVz := liftDirection_smooth G.axial_smooth
  have hr := contDiffOn_along hu hVr hf
  have hR := liftScalar_smooth G.radius_smooth
  have hA : ∀ p ∈ cylinder U, liftScalar R p ≠ 0 := fun p hp => G.radius_ne p.1 hp.1
  exact (((contDiffOn_along hu hVr hr).add ((hR.inv hA).smul hr)).add
    (((hR.pow 2).inv (fun p hp => pow_ne_zero 2 (hA p hp))).smul
      (contDiffOn_along hu contDiffOn_const (contDiffOn_along hu contDiffOn_const hf : ContDiffOn ℝ ∞ (along angularDirection f) (cylinder U))))).add (contDiffOn_along hu hVz (contDiffOn_along hu hVz hf))

theorem Regular.frameLaplacian_smooth {U} {R} {Vr Vz Vt}
    (G : Regular U R Vr Vz Vt) {a : D × ℝ → Fin 3 → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) (cylinder U)) i :
    ContDiffOn ℝ ∞ (fun p => LinearWaveResidual.realFrameLaplacian (liftScalar R)
      (liftDirection Vr) angularDirection (liftDirection Vz) a p i) (cylinder U) := by
  have hθ (j : Fin 3) : ContDiffOn ℝ ∞ (along angularDirection (a · j)) (cylinder U) :=
    contDiffOn_along (cylinder_open G.isOpen) contDiffOn_const (ha j)
  exact (G.scalarLaplacian_smooth (ha i)).add
    ((((liftScalar_smooth G.radius_smooth).pow 2).inv
        (fun p hp => pow_ne_zero 2 (G.radius_ne p.1 hp.1))).mul ((((show ∀ j, ContDiffOn ℝ ∞ (fun p => LinearWaveResidual.realAngularGenerator
      (fun k => along angularDirection (a · k) p) j) (cylinder U) by
        intro j
        fin_cases j
        · exact (hθ 1).neg
        · exact hθ 0
        · exact contDiffOn_const) i).const_smul (2 : ℝ)).add ((show ∀ j, ContDiffOn ℝ ∞ (fun p => LinearWaveResidual.realAngularGenerator
      (LinearWaveResidual.realAngularGenerator (a p)) j) (cylinder U) by
        intro j
        fin_cases j
        · exact (ha 0).neg
        · exact (ha 1).neg
        · exact contDiffOn_const) i)))

noncomputable def meanFrameLaplacian (R : D → ℝ) (Vr Vz : D → D)
    (a : D → Fin 3 → ℝ) (x : D) (i : Fin 3) : ℝ :=
  meanScalarLaplacian R Vr Vz (a · i) x + (R x ^ 2)⁻¹ *
    LinearWaveResidual.realAngularGenerator (LinearWaveResidual.realAngularGenerator (a x)) i

theorem Regular.conservativeFlux_smooth {U} {R} {Vr Vz Vt}
    (G : Regular U R Vr Vz Vt) {J : Fin 3 → Fin 3 → D × ℝ → ℝ}
    (hJ : ∀ i j, ContDiffOn ℝ ∞ (J i j) (cylinder U)) i :
    ContDiffOn ℝ ∞ (fun p => conservativeFlux (liftScalar R) (liftDirection Vr)
      angularDirection (liftDirection Vz) J p i) (cylinder U) := by
  have hr j k := contDiffOn_along (cylinder_open G.isOpen) (liftDirection_smooth G.radial_smooth) (hJ j k)
  have hz j k := contDiffOn_along (cylinder_open G.isOpen) (liftDirection_smooth G.axial_smooth) (hJ j k)
  have hθ j k : ContDiffOn ℝ ∞ (along angularDirection (J j k)) (cylinder U) :=
    contDiffOn_along (cylinder_open G.isOpen) contDiffOn_const (hJ j k)
  have hR := liftScalar_smooth G.radius_smooth
  have hn : ∀ p ∈ cylinder U, liftScalar R p ≠ 0 := fun p hp => G.radius_ne p.1 hp.1
  fin_cases i
  · exact ((((hr 0 0).add ((hJ 0 0).div hR hn)).add ((hθ 1 0).div hR hn)).add
      (hz 2 0)).sub ((hJ 1 1).div hR hn)
  · exact (((hr 0 1).add (((hJ 0 1).const_smul (2 : ℝ)).div hR hn)).add
      ((hθ 1 1).div hR hn)).add (hz 2 1)
  · exact (((hr 0 2).add ((hJ 0 2).div hR hn)).add ((hθ 1 2).div hR hn)).add (hz 2 2)

noncomputable def realGradient (R : D × ℝ → ℝ) (Vr Vθ Vz : D × ℝ → D × ℝ)
    (p : D × ℝ → ℝ) (x : D × ℝ) : Fin 3 → ℝ :=
  ![along Vr p x, (R x)⁻¹ * along Vθ p x, along Vz p x]

noncomputable def meanGradient (Vr Vz : D → D) (p : D → ℝ) (x : D) : Fin 3 → ℝ :=
  ![along Vr p x, 0, along Vz p x]

theorem Regular.gradient_smooth {U} {R} {Vr Vz Vt}
    (G : Regular U R Vr Vz Vt) {p : D × ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ p (cylinder U)) i :
    ContDiffOn ℝ ∞ (fun x => realGradient (liftScalar R) (liftDirection Vr)
      angularDirection (liftDirection Vz) p x i) (cylinder U) := by
  fin_cases i
  · exact contDiffOn_along (cylinder_open G.isOpen) (liftDirection_smooth G.radial_smooth) hp
  · exact ((liftScalar_smooth G.radius_smooth).inv
      (fun x hx => G.radius_ne x.1 hx.1)).mul
        (contDiffOn_along (cylinder_open G.isOpen) contDiffOn_const hp)
  · exact contDiffOn_along (cylinder_open G.isOpen) (liftDirection_smooth G.axial_smooth) hp

noncomputable def realNonlinearResidual (ε : ℝ) (R : D × ℝ → ℝ)
    (Vr Vθ Vz Vt : D × ℝ → D × ℝ) (B a : D × ℝ → Fin 3 → ℝ)
    (p : D × ℝ → ℝ) (x : D × ℝ) : Fin 3 → ℝ :=
  LinearWaveResidual.realComponentLinearResidual ε R Vr Vθ Vz Vt B a p x +
    LinearWaveResidual.realTransport R Vr Vθ Vz a a x

theorem realNonlinearResidual_conservative ε R
    Vr Vθ Vz Vt {B a} p
    {x : D × ℝ} (hB : ∀ i, DifferentiableAt ℝ (B · i) x)
    (ha : ∀ i, DifferentiableAt ℝ (a · i) x)
    (hBd : realDivergence R Vr Vθ Vz B x = 0)
    (had : realDivergence R Vr Vθ Vz a x = 0) i :
    realNonlinearResidual ε R Vr Vθ Vz Vt B a p x i =
      along Vt (a · i) x + conservativeFlux R Vr Vθ Vz (quadraticFlux B a) x i +
      realGradient R Vr Vθ Vz p x i - ε * LinearWaveResidual.realFrameLaplacian R Vr Vθ Vz a x i := by
  rw [← congrFun (advectionIncrement_eq_conservative R Vr Vθ Vz hB ha hBd had) i]
  simp [realNonlinearResidual, LinearWaveResidual.realComponentLinearResidual,
    advectionIncrement, realGradient, Pi.add_apply]
  ring

noncomputable def meanExpression (ε : ℝ) (R : D → ℝ) (Vr Vz Vt : D → D)
    (a : D → Fin 3 → ℝ) (p : D → ℝ) (J : Fin 3 → Fin 3 → D → ℝ)
    (x : D) (i : Fin 3) : ℝ :=
  along Vt (a · i) x + meanConservativeFlux R Vr Vz J x i +
    meanGradient Vr Vz p x i - ε * meanFrameLaplacian R Vr Vz a x i

theorem dr_eq_along o f
    n (x : D) : o.dr f n x = along (radialVector o n) (f n) x := by
  simp [MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative,
    radialVector, along, map_add, map_smul, smul_eq_mul]
  ring

theorem dz_eq_along o f
    n (x : D) : o.dz f n x = along (axialVector o n) (f n) x := by simp [MeanIncrementBounds.Operators.dz, axialVector, along, map_smul, smul_eq_mul]

theorem time_eq_along o f
    n (x : D) : o.time f n x = along (temporalVector o n) (f n) x := by
  simp [MeanIncrementBounds.Operators.time, MeanIncrementBounds.Operators.fastTime,
    MeanIncrementBounds.Operators.slowTime, temporalVector, along, map_sub, map_smul,
    Pi.add_apply, smul_eq_mul]
  ring

theorem radialDiv_eq o c
    f n (x : D) :
    o.radialDiv c f n x = along (radialVector o n) (f n) x + c * f n x / o.radius x := by
  simp [MeanIncrementBounds.Operators.radialDiv, dr_eq_along, Pi.add_apply,
    Pi.smul_apply, Pi.mul_apply, MeanIncrementBounds.Operators.invRadius]
  ring

theorem viscosity_eq o c
    f n (x : D) :
    o.viscosity c f n x = o.epsilon n *
      (meanScalarLaplacian o.radius (radialVector o n) (axialVector o n) (f n) x -
        c * (o.radius x ^ 2)⁻¹ * f n x) := by
  simp only [MeanIncrementBounds.Operators.viscosity, dr_eq_along, dz_eq_along,
    MeanIncrementBounds.Operators.invRadius, (funext (dr_eq_along o f n) : (o.dr f n ·) = along (radialVector o n) (f n)), (funext (dz_eq_along o f n) : (o.dz f n ·) = along (axialVector o n) (f n)), meanScalarLaplacian]
  ring

noncomputable def tripleVector (m : MeanIncrementBounds.Triple D) (n : ℕ) (x : D) : Fin 3 → ℝ :=
  ![m.radial n x, m.angular n x, m.axial n x]

noncomputable def baseLift (c : CorrectionState.Context D) (n : ℕ) (p : D × ℝ) : Fin 3 → ℝ :=
  tripleVector c.base n p.1

noncomputable def perturbation (u : CorrectionState.State D) (n : ℕ) (p : D × ℝ) : Fin 3 → ℝ :=
  tripleVector u.mean n p.1 + u.oscillation n p

attribute [local simp] tripleVector

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem totalVelocity_eq c (u : CorrectionState.State D) n :
    u.totalVelocity c n = fun p => baseLift c n p + perturbation u n p := by
  funext p i
  fin_cases i <;> simp [CorrectionState.State.totalVelocity, baseLift, perturbation,
    vecHead, vecTail] <;> ring

theorem tripleVector_smooth {U} {m : MeanIncrementBounds.Triple D}
    (hm : MeanIncrementBounds.SmoothTriple U m) n i :
    ContDiffOn ℝ ∞ (tripleVector m n · i) U := by
  fin_cases i
  · exact hm.radial n
  · exact hm.angular n
  · exact hm.axial n

/-- Primitive hypotheses on the actual state. The mean-PDE identity is a
conclusion, and is not a field of this structure. -/
structure MeanHypotheses (U : Set D) (c : CorrectionState.Context D) (u : CorrectionState.State D) : Prop where
  isOpen : IsOpen U
  radius_smooth : ContDiffOn ℝ ∞ c.operators.radius U
  radius_ne : ∀ x ∈ U, c.operators.radius x ≠ 0
  profile_smooth : ContDiffOn ℝ ∞ c.operators.radialProfile U
  base_smooth : MeanIncrementBounds.SmoothTriple U c.base
  mean_smooth : MeanIncrementBounds.SmoothTriple U u.mean
  pressure_smooth : MeanIncrementBounds.SmoothOn U u.pressure
  oscillation_smooth : ∀ n i, ContDiffOn ℝ ∞ (u.oscillation n · i) (cylinder U)
  oscillatoryPressure_smooth : ∀ n, ContDiffOn ℝ ∞ (u.oscillatoryPressure n) (cylinder U)
  oscillation_periodic : ∀ n i, PeriodicOn U (u.oscillation n · i)
  oscillatoryPressure_periodic : ∀ n, PeriodicOn U (u.oscillatoryPressure n)
  oscillation_mean_zero : ∀ n x, x ∈ U → ∀ i,
    CorrectionState.angularAverage (fun k p => u.oscillation k p i) n x = 0
  oscillatoryPressure_mean_zero : ∀ n x, x ∈ U → CorrectionState.angularAverage u.oscillatoryPressure n x = 0
  base_divergence : ∀ n p, p ∈ cylinder U → realDivergence
    (liftScalar c.operators.radius) (radialDirection c n) angularDirection (axialDirection c n)
      (baseLift c n) p = 0
  total_divergence : ∀ n p, p ∈ cylinder U → realDivergence
    (liftScalar c.operators.radius) (radialDirection c n) angularDirection (axialDirection c n)
      (u.totalVelocity c n) p = 0
  base_error_continuous : ∀ n x, x ∈ U → ∀ i, Continuous (fun θ => u.errors.base n (x, θ) i)
  excluded_continuous : ∀ n x, x ∈ U → ∀ i, Continuous (fun θ => u.errors.total n (x, θ) i)

theorem MeanHypotheses.regular {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) n :
    Regular U c.operators.radius (radialVector c.operators n) (axialVector c.operators n)
      (temporalVector c.operators n) where
  isOpen := H.isOpen
  radius_smooth := H.radius_smooth
  radius_ne := H.radius_ne
  radial_smooth := contDiffOn_const.add
    ((H.profile_smooth.const_smul (c.operators.radialFrequency n)).smul contDiffOn_const)
  axial_smooth := contDiffOn_const
  time_smooth := contDiffOn_const

theorem MeanHypotheses.baseLift_smooth {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) n i :
    ContDiffOn ℝ ∞ (baseLift c n · i) (cylinder U) :=
  liftScalar_smooth (tripleVector_smooth H.base_smooth n i)

theorem MeanHypotheses.perturbation_smooth {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) n i :
    ContDiffOn ℝ ∞ (perturbation u n · i) (cylinder U) :=
  (liftScalar_smooth (tripleVector_smooth H.mean_smooth n i)).add (H.oscillation_smooth n i)

theorem MeanHypotheses.pressureIncrement_smooth {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) n :
    ContDiffOn ℝ ∞ (u.totalPressureIncrement n) (cylinder U) :=
  (liftScalar_smooth (H.pressure_smooth n)).add (H.oscillatoryPressure_smooth n)

theorem realDivergence_add R Vr Vθ Vz
    {a b} {p : D × ℝ}
    (ha : ∀ i, DifferentiableAt ℝ (a · i) p)
    (hb : ∀ i, DifferentiableAt ℝ (b · i) p) :
    realDivergence R Vr Vθ Vz (fun y => a y + b y) p =
      realDivergence R Vr Vθ Vz a p + realDivergence R Vr Vθ Vz b p := by
  simp [realDivergence, Pi.add_apply, along_add _ (ha 0) (hb 0),
    along_add _ (ha 1) (hb 1), along_add _ (ha 2) (hb 2)]
  ring

theorem MeanHypotheses.perturbation_divergence {U} {c} {u}
    (H : MeanHypotheses U c u) n {p : D × ℝ} (hp : p ∈ cylinder U) :
    realDivergence (liftScalar c.operators.radius) (radialDirection c n) angularDirection
      (axialDirection c n) (perturbation u n) p = 0 := by
  have hd := H.total_divergence n p hp
  rw [totalVelocity_eq, realDivergence_add _ _ _ _
    (fun i => ((H.baseLift_smooth n i).contDiffAt ((cylinder_open H.isOpen).mem_nhds hp)).differentiableAt (by simp))
    (fun i => ((H.perturbation_smooth n i).contDiffAt ((cylinder_open H.isOpen).mem_nhds hp)).differentiableAt (by simp)),
    H.base_divergence n p hp, zero_add] at hd
  exact hd

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem periodic_lift U (f : D → ℝ) : PeriodicOn U (liftScalar f) :=
  fun _ _ _ => rfl

theorem MeanHypotheses.baseLift_periodic {U} {c} {u : CorrectionState.State D}
    (_H : MeanHypotheses U c u) n i : PeriodicOn U (baseLift c n · i) :=
  periodic_lift U (tripleVector c.base n · i)

theorem MeanHypotheses.perturbation_periodic {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) n i : PeriodicOn U (perturbation u n · i) :=
  (periodic_lift U (tripleVector u.mean n · i)).add (H.oscillation_periodic n i)

theorem MeanHypotheses.pressureIncrement_periodic {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) n : PeriodicOn U (u.totalPressureIncrement n) :=
  (periodic_lift U (u.pressure n)).add (H.oscillatoryPressure_periodic n)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem avg_affine (a : D → ℝ) {f} {x}
    (hf : Continuous (fun θ => f (x, θ))) (hz : avg f x = 0) :
    avg (fun p => a p.1 + f p) x = a x := by
  rw [avg_add (continuous_const : Continuous (fun _ => a x)) hf,
    show (fun p => a p.1) = liftScalar a from rfl,
    avg_lift, hz, add_zero]

theorem MeanHypotheses.avg_perturbation {U} {c} {u}
    (H : MeanHypotheses U c u) n {x : D} (hx : x ∈ U) i :
    avg (perturbation u n · i) x = tripleVector u.mean n x i := avg_affine (fun y => tripleVector u.mean n y i) (f := fun p => u.oscillation n p i)
    (x := x) (continuous_slice H.isOpen (H.oscillation_smooth n i).continuousOn hx)
    (H.oscillation_mean_zero n x hx i)

theorem MeanHypotheses.avg_pressureIncrement {U} {c} {u}
    (H : MeanHypotheses U c u) n {x : D} (hx : x ∈ U) :
    avg (u.totalPressureIncrement n) x = u.pressure n x := avg_affine (u.pressure n) (f := u.oscillatoryPressure n) (x := x)
    (continuous_slice H.isOpen (H.oscillatoryPressure_smooth n).continuousOn hx)
    (H.oscillatoryPressure_mean_zero n x hx)

noncomputable def stateFlux (c : CorrectionState.Context D) (u : CorrectionState.State D)
    (i j : Fin 3) (n : ℕ) (x : D) : ℝ :=
  tripleVector c.base n x i * tripleVector u.mean n x j +
    tripleVector u.mean n x i * tripleVector c.base n x j +
    tripleVector u.mean n x i * tripleVector u.mean n x j + u.covariance i j n x

theorem MeanHypotheses.avg_quadraticFlux {U} {c} {u}
    (H : MeanHypotheses U c u) n {x : D} (hx : x ∈ U) i j :
    avg (quadraticFlux (baseLift c n) (perturbation u n) i j) x = stateFlux c u i j n x := by
  have hac k := continuous_slice H.isOpen (H.perturbation_smooth n k).continuousOn hx
  have hoc k := continuous_slice H.isOpen (H.oscillation_smooth n k).continuousOn hx
  have hB : avg (fun p => perturbation u n p i * perturbation u n p j) x =
      tripleVector u.mean n x i * tripleVector u.mean n x j + u.covariance i j n x :=
    (fun (a b : D → ℝ) {f g : D × ℝ → ℝ} {x : D}
      (hf : Continuous (fun θ : ℝ => f (x, θ))) (hg : Continuous (fun θ : ℝ => g (x, θ)))
      (hf0 : avg f x = 0) (hg0 : avg g x = 0) ↦ show avg (fun p => (a p.1 + f p) * (b p.1 + g p)) x = a x * b x + avg (fun p => f p * g p) x by
        have hab : Continuous (fun _ : ℝ => a x * b x) := continuous_const
        have hA : avg (fun p => a p.1 * b p.1) x = a x * b x :=
          congrFun (avg_lift (fun y => a y * b y)) x
        rw [(show (fun p => (a p.1 + f p) * (b p.1 + g p)) =
            (fun p => a p.1 * b p.1 + a p.1 * g p + b p.1 * f p + f p * g p) by
            funext p
            ring), avg_add ((hab.add (constant_mul_continuous (a x) hg)).add
            (constant_mul_continuous (b x) hf)) (hf.mul hg),
          avg_add (hab.add (constant_mul_continuous (a x) hg)) (constant_mul_continuous (b x) hf),
          avg_add hab (constant_mul_continuous (a x) hg),
          hA,
          avg_mul_left a g x, avg_mul_left b f x, hf0, hg0]
        ring) (tripleVector u.mean n · i) (tripleVector u.mean n · j)
      (f := fun p => u.oscillation n p i) (g := fun p => u.oscillation n p j) (x := x) (hoc i) (hoc j)
      (H.oscillation_mean_zero n x hx i) (H.oscillation_mean_zero n x hx j)
  change avg (fun p => tripleVector c.base n p.1 i * perturbation u n p j +
      perturbation u n p i * tripleVector c.base n p.1 j +
      perturbation u n p i * perturbation u n p j) x = _
  rw [avg_add ((constant_mul_continuous (tripleVector c.base n x i) (hac j)).add
      ((hac i).mul (continuous_const : Continuous (fun _ => tripleVector c.base n x j))))
      ((hac i).mul (hac j)),
    avg_add (constant_mul_continuous (tripleVector c.base n x i) (hac j))
      ((hac i).mul (continuous_const : Continuous (fun _ => tripleVector c.base n x j))),
    avg_mul_left (tripleVector c.base n · i) _ x,
    avg_mul_right _ (tripleVector c.base n · j) x,
    H.avg_perturbation n hx i, H.avg_perturbation n hx j, hB]
  simp [stateFlux]
  ring

theorem MeanHypotheses.covariance_smooth {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) i j : MeanIncrementBounds.SmoothOn U (u.covariance i j) := by
  intro n
  exact (fun {U : Set D} hU {f : D × ℝ → ℝ}
      hf ↦ ((parameterIntegral_smooth hU hf 0 period).div_const period : ContDiffOn ℝ ∞ (avg f) U)) H.isOpen ((H.oscillation_smooth n i).mul (H.oscillation_smooth n j))

theorem MeanHypotheses.stateFlux_smooth {U} {c} {u : CorrectionState.State D}
    (H : MeanHypotheses U c u) i j : MeanIncrementBounds.SmoothOn U (stateFlux c u i j) := by
  intro n
  have hb k := tripleVector_smooth H.base_smooth n k
  have hm k := tripleVector_smooth H.mean_smooth n k
  exact ((((hb i).mul (hm j)).add ((hm i).mul (hb j))).add ((hm i).mul (hm j))).add
    (H.covariance_smooth i j n)

attribute [local simp] meanFrameLaplacian

attribute [local simp] CorrectionState.State.reducedMeanResidual

attribute [local simp] meanConservativeFlux

attribute [local simp] cons_val_one

attribute [local simp] meanExpression

attribute [local simp] cons_val_zero

attribute [local simp] stateFlux

attribute [local simp] meanGradient

attribute [local simp] virtualDivergence

attribute [local simp] time_eq_along

attribute [local simp] Pi.sub_apply

attribute [local simp] viscosity_eq

theorem meanExpression_state {U} {c} {u}
    (H : MeanHypotheses U c u) n {x : D} (hx : x ∈ U) i :
    meanExpression (c.operators.epsilon n) c.operators.radius (radialVector c.operators n)
      (axialVector c.operators n) (temporalVector c.operators n) (tripleVector u.mean n)
      (u.pressure n) (fun j k => stateFlux c u j k n) x i + virtualDivergence c n (x, 0) i =
        u.reducedMeanResidual c n x i := by
  have h11 := congrFun (congrFun ((show stateFlux c u 1 1 = MeanIncrementBounds.radialAngular c.base u.mean + u.covariance 1 1 by
      funext n x
      simp [MeanIncrementBounds.radialAngular]
      ring)) n) x
  simp [Pi.add_apply] at h11
  fin_cases i
  · simp [CorrectionState.State.radialResidual,
      CorrectionState.State.gr, MeanIncrementBounds.gr, Pi.add_apply, Pi.mul_apply]
    rw [← (fun c u ↦ show stateFlux c u 0 0 = MeanIncrementBounds.radialRadial c.base u.mean + u.covariance 0 0 by
        funext n x
        simp [MeanIncrementBounds.radialRadial]
        ring), ← (fun c u ↦ show stateFlux c u 2 0 = MeanIncrementBounds.axialRadial c.base u.mean + u.covariance 2 0 by
        funext n x
        simp [MeanIncrementBounds.axialRadial]
        ring), ← h11]
    simp [radialDiv_eq, dz_eq_along, dr_eq_along,
      MeanIncrementBounds.Operators.invRadius]
    ring

  · simp [CorrectionState.State.thetaResidual,
      MeanIncrementBounds.thetaResidual]
    rw [← (fun c u ↦ show stateFlux c u 0 1 = MeanIncrementBounds.thetaRadial c.base u.mean + u.covariance 0 1 by
        funext n x
        rfl), ← (fun c u ↦ show stateFlux c u 2 1 = MeanIncrementBounds.thetaAxial c.base u.mean + u.covariance 2 1 by
        funext n x
        simp [MeanIncrementBounds.thetaAxial]
        ring)]
    simp [radialDiv_eq, dz_eq_along]
    ring
  · simp [CorrectionState.State.axialResidual,
      MeanIncrementBounds.axialResidual, cons_val_two,
      tail_cons, Pi.add_apply]
    rw [← (fun c u ↦ show stateFlux c u 0 2 = MeanIncrementBounds.axialRadial c.base u.mean + u.covariance 0 2 by
        funext n x
        rfl), ← (fun c u ↦ show stateFlux c u 2 2 = MeanIncrementBounds.axialAxial c.base u.mean + u.covariance 2 2 by
        funext n x
        simp [MeanIncrementBounds.axialAxial]
        ring), (c.operators.dz_add H.isOpen (H.stateFlux_smooth 2 2) H.pressure_smooth n hx)]
    simp [radialDiv_eq, dz_eq_along, cons_val_two, head_cons, tail_cons,
      zero_mul, mul_zero, sub_zero]
    ring

noncomputable def nonlinearField (c : CorrectionState.Context D) (u : CorrectionState.State D) :
    CorrectionState.Oscillation D := fun n p i =>
  (nonlinearResidual (c.operators.epsilon n) (liftScalar c.operators.radius)
    (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
    (complexBase c n) (complexPerturbation u n) (complexPressure u n) p i).re

theorem MeanHypotheses.nonlinearField_eq_real {U} {c} {u}
    (H : MeanHypotheses U c u) n {p : D × ℝ} (hp : p ∈ cylinder U) i :
    nonlinearField c u n p i =
      realNonlinearResidual (c.operators.epsilon n) (liftScalar c.operators.radius)
        (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
        (baseLift c n) (perturbation u n) (u.totalPressureIncrement n) p i := by
  unfold nonlinearField
  rw [(fun c n ↦ show complexBase c n = LinearWaveResidual.realLift (baseLift c n) by
      funext p i
      fin_cases i <;> rfl), (fun u n ↦ show complexPerturbation u n = LinearWaveResidual.realLift (perturbation u n) by
      funext p i
      fin_cases i <;> rfl)]
  exact (fun {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
      G ε {B a : D × ℝ → Fin 3 → ℝ} {p : D × ℝ → ℝ}
      (hB : ∀ i, ContDiffOn ℝ ∞ (B · i) (cylinder U))
      (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) (cylinder U))
      (hp : ContDiffOn ℝ ∞ p (cylinder U)) {x : D × ℝ} (hx : x ∈ cylinder U) i ↦ show (nonlinearResidual ε (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz)
        (liftDirection Vt) (LinearWaveResidual.realLift B) (LinearWaveResidual.realLift a)
        (fun y => (p y : ℂ)) x i).re =
        realNonlinearResidual ε (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz)
          (liftDirection Vt) B a p x i by
      have ho := cylinder_open G.isOpen
      have hl := congrFun (LinearWaveResidual.realMap_linearResidual Complex.reCLM ε (liftScalar R)
        (liftDirection Vt) (B := B) (a := LinearWaveResidual.realLift a) (p := fun y => (p y : ℂ))
        (Vθ := angularDirection)
        ho (liftDirection_smooth G.radial_smooth) contDiffOn_const (liftDirection_smooth G.axial_smooth)
        (fun j ↦ (Complex.ofRealCLM.contDiff.comp_contDiffOn (ha j) : ContDiffOn ℝ ∞ (fun y => (a y j : ℂ)) (cylinder U))) (fun j ↦ (((hB j).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))) (((Complex.ofRealCLM.contDiff.comp_contDiffOn hp : ContDiffOn ℝ ∞ (fun y => (p y : ℂ)) (cylinder U)).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) hx) i
      simp [nonlinearResidual, Pi.add_apply, Complex.add_re, (WaveInteractionBounds.transport_realLift (liftScalar R) (liftDirection Vr)
          angularDirection (liftDirection Vz) a (fun j ↦ (((ha j).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))) i), Complex.ofReal_re]
      congr 1) (H.regular n) _ (H.baseLift_smooth n)
    (H.perturbation_smooth n) (H.pressureIncrement_smooth n) hp i

theorem MeanHypotheses.nonlinearField_continuous {U} {c} {u}
    (H : MeanHypotheses U c u) n {x : D} (hx : x ∈ U) i :
    Continuous (fun θ => nonlinearField c u n (x, θ) i) := by
  let G := H.regular n
  rw [(show (fun θ => nonlinearField c u n (x, θ) i) = fun θ =>
      along (timeDirection c n) (perturbation u n · i) (x, θ) +
      conservativeFlux (liftScalar c.operators.radius) (radialDirection c n) angularDirection
        (axialDirection c n) (quadraticFlux (baseLift c n) (perturbation u n)) (x, θ) i +
      realGradient (liftScalar c.operators.radius) (radialDirection c n) angularDirection
        (axialDirection c n) (u.totalPressureIncrement n) (x, θ) i -
      c.operators.epsilon n * LinearWaveResidual.realFrameLaplacian (liftScalar c.operators.radius)
        (radialDirection c n) angularDirection (axialDirection c n) (perturbation u n) (x, θ) i by
      funext θ
      have hp : (x, θ) ∈ cylinder U := ⟨hx, mem_univ θ⟩
      rw [H.nonlinearField_eq_real n hp i]
      exact realNonlinearResidual_conservative _ _ _ _ _ _ _
        (fun j => ((H.baseLift_smooth n j).contDiffAt ((cylinder_open H.isOpen).mem_nhds hp)).differentiableAt (by simp))
        (fun j => ((H.perturbation_smooth n j).contDiffAt ((cylinder_open H.isOpen).mem_nhds hp)).differentiableAt (by simp))
        (H.base_divergence n (x, θ) hp) (H.perturbation_divergence n hp) i)]
  exact (((continuous_slice H.isOpen
      (contDiffOn_along (cylinder_open H.isOpen) (liftDirection_smooth G.time_smooth)
        (H.perturbation_smooth n i)).continuousOn hx).add (continuous_slice H.isOpen (G.conservativeFlux_smooth (quadraticFlux_smooth (H.baseLift_smooth n) (H.perturbation_smooth n)) i).continuousOn hx)).add (continuous_slice H.isOpen (G.gradient_smooth (H.pressureIncrement_smooth n) i).continuousOn hx)).sub (constant_mul_continuous (c.operators.epsilon n) (continuous_slice H.isOpen (G.frameLaplacian_smooth (H.perturbation_smooth n) i).continuousOn hx))

theorem MeanHypotheses.avg_nonlinearField {U} {c} {u}
    (H : MeanHypotheses U c u) n {x : D} (hx : x ∈ U) i :
    avg (nonlinearField c u n · i) x =
      meanExpression (c.operators.epsilon n) c.operators.radius (radialVector c.operators n)
        (axialVector c.operators n) (temporalVector c.operators n) (tripleVector u.mean n)
        (u.pressure n) (fun j k => stateFlux c u j k n) x i := by
  calc
    _ = avg (fun p => realNonlinearResidual (c.operators.epsilon n) (liftScalar c.operators.radius)
        (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
        (baseLift c n) (perturbation u n) (u.totalPressureIncrement n) p i) x :=
      avg_congr (fun p hp => H.nonlinearField_eq_real n hp i) hx
    _ = meanExpression (c.operators.epsilon n) c.operators.radius (radialVector c.operators n)
        (axialVector c.operators n) (temporalVector c.operators n)
        (fun y j => avg (perturbation u n · j) y) (avg (u.totalPressureIncrement n))
        (fun j k => avg (quadraticFlux (baseLift c n) (perturbation u n) j k)) x i :=
      (fun {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
      G ε {B a : D × ℝ → Fin 3 → ℝ} {p : D × ℝ → ℝ}
      (hB : ∀ i, ContDiffOn ℝ ∞ (B · i) (cylinder U))
      (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) (cylinder U))
      (hp : ContDiffOn ℝ ∞ p (cylinder U))
      (hE : ∀ i, PeriodicOn U (B · i))
      (hD : ∀ i, PeriodicOn U (a · i)) (hF : PeriodicOn U p)
      (hBd : ∀ y ∈ cylinder U, realDivergence (liftScalar R) (liftDirection Vr)
        angularDirection (liftDirection Vz) B y = 0)
      (had : ∀ y ∈ cylinder U, realDivergence (liftScalar R) (liftDirection Vr)
        angularDirection (liftDirection Vz) a y = 0)
      {x : D} (hx : x ∈ U) i ↦ show avg (fun y => realNonlinearResidual ε (liftScalar R) (liftDirection Vr) angularDirection
        (liftDirection Vz) (liftDirection Vt) B a p y i) x =
        meanExpression ε R Vr Vz Vt (fun y j => avg (a · j) y) (avg p)
          (fun j k => avg (quadraticFlux B a j k)) x i by
          have hu := cylinder_open G.isOpen
          have hJ j k := quadraticFlux_smooth hB ha j k
          have hc := continuous_slice G.isOpen (G.conservativeFlux_smooth hJ i).continuousOn hx
          have ht := continuous_slice G.isOpen
            (contDiffOn_along hu (liftDirection_smooth G.time_smooth) (ha i)).continuousOn hx
          have hg := continuous_slice G.isOpen (G.gradient_smooth hp i).continuousOn hx
          rw [avg_congr (show EqOn (fun y => realNonlinearResidual ε (liftScalar R) (liftDirection Vr) angularDirection
              (liftDirection Vz) (liftDirection Vt) B a p y i)
              (fun y => along (liftDirection Vt) (a · i) y +
                conservativeFlux (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz)
                  (quadraticFlux B a) y i +
                realGradient (liftScalar R) (liftDirection Vr) angularDirection (liftDirection Vz) p y i -
                ε * LinearWaveResidual.realFrameLaplacian (liftScalar R) (liftDirection Vr)
                  angularDirection (liftDirection Vz) a y i) (cylinder U) by
              intro y hy
              exact realNonlinearResidual_conservative ε _ _ _ _ _ p
                (fun j => ((hB j).contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp))
                (fun j => ((ha j).contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp))
                (hBd y hy) (had y hy) i) hx, avg_sub ((ht.add hc).add hg) (constant_mul_continuous ε (continuous_slice G.isOpen (G.frameLaplacian_smooth ha i).continuousOn hx)),
            avg_add (ht.add hc) hg, avg_add ht hc, avg_const_mul,
            (fun {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
              G {J : Fin 3 → Fin 3 → D × ℝ → ℝ}
              (hJ : ∀ i j, ContDiffOn ℝ ∞ (J i j) (cylinder U))
              (hp : ∀ i j, PeriodicOn U (J i j)) {x : D} (hx : x ∈ U) i ↦ show avg (fun p => conservativeFlux (liftScalar R) (liftDirection Vr) angularDirection
                (liftDirection Vz) J p i) x =
                meanConservativeFlux R Vr Vz (fun i j => avg (J i j)) x i by
                have hJc j k := continuous_slice G.isOpen (hJ j k).continuousOn hx
                have hrc j k := continuous_slice G.isOpen
                  (contDiffOn_along (cylinder_open G.isOpen) (liftDirection_smooth G.radial_smooth) (hJ j k)).continuousOn hx
                have hzc j k := continuous_slice G.isOpen
                  (contDiffOn_along (cylinder_open G.isOpen) (liftDirection_smooth G.axial_smooth) (hJ j k)).continuousOn hx
                have hθc j k : Continuous (fun θ => along angularDirection (J j k) (x, θ)) :=
                  continuous_slice G.isOpen
                    (contDiffOn_along (cylinder_open G.isOpen) contDiffOn_const (hJ j k)).continuousOn hx
                have hA j (c : ℝ) : avg (fun p =>
                    along (liftDirection Vr) (J 0 j) p + c * J 0 j p / R p.1 +
                      along angularDirection (J 1 j) p / R p.1 + along (liftDirection Vz) (J 2 j) p) x =
                    along Vr (avg (J 0 j)) x + c * avg (J 0 j) x / R x + along Vz (avg (J 2 j)) x := by
                  rw [avg_add (((hrc 0 j).add ((continuous_const.mul (hJc 0 j)).div_const (R x))).add
                      ((hθc 1 j).div_const (R x))) (hzc 2 j),
                    avg_add ((hrc 0 j).add ((continuous_const.mul (hJc 0 j)).div_const (R x)))
                      ((hθc 1 j).div_const (R x)),
                    avg_add (hrc 0 j) ((continuous_const.mul (hJc 0 j)).div_const (R x)),
                    avg_div, avg_div, avg_const_mul, (fun j k ↦ (along_avg G.isOpen (hJ j k) Vr hx).symm), (fun j k ↦ (along_avg G.isOpen (hJ j k) Vz hx).symm), (fun j k ↦ avg_theta_zero G.isOpen (hJ j k) (hp j k) hx)]
                  simp
                fin_cases i
                · have hs := avg_sub (x := x)
                          (f := fun p => along (liftDirection Vr) (J 0 0) p + 1 * J 0 0 p / R p.1 +
                            along angularDirection (J 1 0) p / R p.1 + along (liftDirection Vz) (J 2 0) p)
                          (g := fun p => J 1 1 p / R p.1) ((fun j c ↦ ((((hrc 0 j).add ((continuous_const.mul (hJc 0 j)).div_const (R x))).add
                              ((hθc 1 j).div_const (R x))).add (hzc 2 j) : Continuous (fun θ =>
                          along (liftDirection Vr) (J 0 j) (x, θ) + c * J 0 j (x, θ) / R x +
                            along angularDirection (J 1 j) (x, θ) / R x + along (liftDirection Vz) (J 2 j) (x, θ)))) 0 1) ((hJc 1 1).div_const (R x))
                  rw [hA, avg_div] at hs
                  simp [conservativeFlux, liftScalar, one_mul] at hs ⊢
                  exact hs
                · exact hA 1 2
                · have h := hA 2 1
                  simp [one_mul] at h
                  exact h) G hJ (fun j k ↦ ((fun {U : Set D} {B a : D × ℝ → Fin 3 → ℝ}
                      (hB : ∀ i, PeriodicOn U (B · i))
                      (ha : ∀ i, PeriodicOn U (a · i)) (i j : Fin 3) ↦ ((((hB i).mul (ha j)).add ((ha i).mul (hB j))).add ((ha i).mul (ha j)) : PeriodicOn U (quadraticFlux B a i j))) hE hD j k)) hx, (fun {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
              G {p : D × ℝ → ℝ}
              (hp : ContDiffOn ℝ ∞ p (cylinder U)) (hG : PeriodicOn U p)
              {x : D} (hx : x ∈ U) i ↦ show avg (fun y => realGradient (liftScalar R) (liftDirection Vr) angularDirection
                (liftDirection Vz) p y i) x = meanGradient Vr Vz (avg p) x i by
                fin_cases i
                · exact (along_avg G.isOpen hp Vr hx).symm
                · change avg (fun y => (R y.1)⁻¹ * along angularDirection p y) x = 0
                  rw [avg_mul_left (fun y => (R y)⁻¹) _ x, avg_theta_zero G.isOpen hp hG hx, mul_zero]
                · exact (along_avg G.isOpen hp Vz hx).symm) G hp hF hx,
            (fun {U : Set D} {R : D → ℝ} {Vr Vz Vt : D → D}
              G {a : D × ℝ → Fin 3 → ℝ}
              (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) (cylinder U))
              (hp : ∀ i, PeriodicOn U (a · i)) {x : D} (hx : x ∈ U) i ↦ show avg (fun p => LinearWaveResidual.realFrameLaplacian (liftScalar R)
                (liftDirection Vr) angularDirection (liftDirection Vz) a p i) x =
                meanFrameLaplacian R Vr Vz (fun y j => avg (a · j) y) x i by
                have hL j := continuous_slice G.isOpen (G.scalarLaplacian_smooth (ha j)).continuousOn hx
                have hθc j : Continuous (fun θ => along angularDirection (a · j) (x, θ)) :=
                  continuous_slice G.isOpen
                    (contDiffOn_along (cylinder_open G.isOpen) contDiffOn_const (ha j)).continuousOn hx
                have hac j := continuous_slice G.isOpen (ha j).continuousOn hx
                have hθ j := avg_theta_zero G.isOpen (ha j) (hp j) hx
                have hC j := avg_scalarLaplacian G (ha j) (hp j) hx
                fin_cases i
                · change avg (fun p => cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection
                          (liftDirection Vz) (a · 0) p + (R p.1 ^ 2)⁻¹ *
                            (2 * (-along angularDirection (a · 1) p) + -a p 0)) x = _
                  rw [avg_add (hL 0) (constant_mul_continuous ((R x ^ 2)⁻¹)
                    ((constant_mul_continuous 2 (hθc 1).neg).add (hac 0).neg)),
                    avg_mul_left (fun y => (R y ^ 2)⁻¹) _ x,
                    avg_add (constant_mul_continuous 2 (hθc 1).neg) (hac 0).neg,
                    avg_const_mul, avg_neg, avg_neg, hθ, hC]
                  simp
                · change avg (fun p => cylindricalLaplacian (liftScalar R) (liftDirection Vr) angularDirection
                          (liftDirection Vz) (a · 1) p + (R p.1 ^ 2)⁻¹ *
                            (2 * along angularDirection (a · 0) p + -a p 1)) x = _
                  rw [avg_add (hL 1) (constant_mul_continuous ((R x ^ 2)⁻¹)
                    ((constant_mul_continuous 2 (hθc 0)).add (hac 1).neg)),
                    avg_mul_left (fun y => (R y ^ 2)⁻¹) _ x,
                    avg_add (constant_mul_continuous 2 (hθc 0)) (hac 1).neg,
                    avg_const_mul, avg_neg, hθ, hC]
                  simp
                · simpa [LinearWaveResidual.realFrameLaplacian] using hC 2) G ha hD hx, ← along_avg G.isOpen (ha i) Vt hx]
          rfl) (H.regular n) _ (H.baseLift_smooth n) (H.perturbation_smooth n)
        (H.pressureIncrement_smooth n) (H.baseLift_periodic n) (H.perturbation_periodic n)
        (H.pressureIncrement_periodic n) (H.base_divergence n)
        (fun p hp => H.perturbation_divergence n hp) hx i
    _ = _ := (fun {U : Set D} hU ε R
      (Vr Vz Vt : D → D) {a b : D → Fin 3 → ℝ} {p q : D → ℝ}
      {J K : Fin 3 → Fin 3 → D → ℝ}
      (hab : ∀ i, EqOn (a · i) (b · i) U)
      (hpq : EqOn p q U) (hJK : ∀ i j, EqOn (J i j) (K i j) U)
      {x : D} (hx : x ∈ U) i ↦ show meanExpression ε R Vr Vz Vt a p J x i = meanExpression ε R Vr Vz Vt b q K x i by
        fin_cases i <;>
          simp [
            meanScalarLaplacian, (fun V j ↦ along_congr hU (hab j) hx (V := V)), (fun V j ↦ ((along_congr hU (fun y hy => along_congr hU (hab j) hy) hx) : along V (along V (a · j)) x = along V (along V (b · j)) x)), (fun V (j k : Fin 3) ↦ along_congr hU (hJK j k) hx (V := V)), (fun V ↦ along_congr hU hpq hx (V := V)), (fun j ↦ hab j hx), (fun (j k : Fin 3) ↦ hJK j k hx)]) H.isOpen _ _ _ _ _
      (fun j y hy => H.avg_perturbation n hy j)
      (fun y hy => H.avg_pressureIncrement n hy)
      (fun j k y hy => H.avg_quadraticFlux n hy j k) hx i

/-- No Gaussian or alias term is silently discarded: the exact angular mean
of the explicitly subtracted total is removed on both sides. -/
theorem angularMean_fullGoodResidual {U} {c} {u}
    (H : MeanHypotheses U c u) n {x : D} (hx : x ∈ U) i :
    angularMeanVector (fullGoodResidual c u) n x i = u.meanGoodResidual c n x i := by
  have hv : Continuous (fun θ => virtualDivergence c n (x, θ) i) := by
    change Continuous (fun _ => virtualDivergence c n (x, 0) i)
    exact continuous_const
  change avg (fun p => nonlinearField c u n p i + virtualDivergence c n p i + u.errors.base n p i -
    u.errors.total n p i) x = _
  have avg_virtualDivergence (c : CorrectionState.Context D) (n : ℕ) (x : D) (i : Fin 3) :
      avg (virtualDivergence c n · i) x = virtualDivergence c n (x, 0) i := congrFun (avg_lift (fun y => virtualDivergence c n (y, 0) i)) x
  rw [avg_sub (((H.nonlinearField_continuous n hx i).add hv).add (H.base_error_continuous n x hx i))
      (H.excluded_continuous n x hx i),
    avg_add ((H.nonlinearField_continuous n hx i).add hv) (H.base_error_continuous n x hx i),
    avg_add (H.nonlinearField_continuous n hx i) hv,
    H.avg_nonlinearField n hx i, avg_virtualDivergence, meanExpression_state H n hx i]
  rfl

section CanonicalGraph

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

end CanonicalGraph

end

end NavierStokes.LiftedMeanResidual
