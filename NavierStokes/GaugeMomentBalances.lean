module

public import NavierStokes.StateMomentBalances
public import NavierStokes.VariableGaugeMean
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import NavierStokes.LocalSignedRequest

@[expose] public section

/-!
# Measured moment balances in the actual moving pressure gauge

The pressure coefficient is the measured second moment of the normalized
physical density. It varies with the true similarity coordinate. All moment
identities below use the actual state residual and the actual pressure recipe.
-/

noncomputable section

namespace NavierStokes.GaugeMomentBalances

open Set Filter Function MeasureTheory
open CorrectionState
open scoped ContDiff Topology BigOperators Interval

abbrev Plane := PressureStream.Plane
abbrev Point := PressureStream.Lift Plane

noncomputable def basePressureCoefficient (a b : ℝ) (hab : a < b) : ℝ :=
  IntegratedMeanBalances.moment 2 (PressureStream.rho a b hab) / 2

noncomputable def pressureCoefficient {S : Type} (g : VariableGaugeMean.GaugeData S)
    (n : ℕ) (s : S) : ℝ :=
  basePressureCoefficient g.radial.inner g.radial.outer g.radial.inner_lt_outer * g.length n s ^ 2

/-- Exact second moment of the scaled, normalized density. -/
theorem rho_second_moment_scale {l a b : ℝ} (hl : 0 < l) (hab : a < b) :
    IntegratedMeanBalances.moment 2
      (PressureStream.rho (l * a) (l * b) (mul_lt_mul_of_pos_left hab hl)) =
      l ^ 2 * IntegratedMeanBalances.moment 2 (PressureStream.rho a b hab) := by
  rw [(show PressureStream.rho (l * a) (l * b) (mul_lt_mul_of_pos_left hab hl) =
      fun r => l⁻¹ * PressureStream.rho a b hab (l⁻¹ * r) by
      funext r
      have hh := MeanChartCompatibility.rho_scale hl hab (r / l)
      rw [mul_div_cancel₀ _ hl.ne'] at hh
      simpa [div_eq_mul_inv, mul_comm] using hh), IntegratedMeanBalances.moment_const_mul]
  change l⁻¹ * (∫ r, r ^ 2 * PressureStream.rho a b hab (l⁻¹ * r)) = _
  rw [SignedStressPrimitive.integral_dilate_weighted 2 _ (inv_pos.2 hl)]
  unfold IntegratedMeanBalances.moment
  field_simp [hl.ne'] ; ring_nf ; field_simp [hl.ne']

section GeneralGauge

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The actual moving-gauge pressure moment. Freezing is used only to apply
a radial integral theorem on one fiber; no slow derivative is frozen. -/
theorem moving_pressure_moment {a b d M} (ha : 0 < a) hab (hd : 0 < d)
    ell (v : Plane) {U} (hU : IsOpen U)
    {f}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : VariableGaugeMean.SupportedGauge a b ell U f)
    (hp : PhysicalMeanDomain.PeriodicOn U f) {s : S} (hsm : s ∈ U) (hl : 0 < ell s) :
    IntegratedMeanBalances.moment 1 (fun R => PressureStream.torusAverage
      (VariableGaugeMean.meanPressure d a b M hab ell v f) (R, s)) =
      -(1 / 2 : ℝ) * IntegratedMeanBalances.moment 2
        (fun R => PressureStream.torusAverage f (R, s)) +
      (basePressureCoefficient a b hab * ell s ^ 2) * PressureStream.pressureMass f s := by
  let F := PhysicalMeanDomain.freezeSlow s f
  have hA : (fun R => PressureStream.torusAverage F (R, s)) =
      (fun R => PressureStream.torusAverage f (R, s)) := by
    funext R
    exact PressureStream.torusAverage_congr_slice (R, s) (fun _ => rfl)
  rw [(show (fun R => PressureStream.torusAverage
      (VariableGaugeMean.meanPressure d a b M hab ell v f) (R, s)) =
      (fun R => PressureStream.torusAverage
        (PressureStream.meanPressure d (ell s * a) (ell s * b) M
          (mul_lt_mul_of_pos_left hab hl) v F) (R, s)) by
      funext R
      exact PressureStream.torusAverage_congr_slice (R, s) ((fun R Y ↦ show VariableGaugeMean.meanPressure d a b M hab ell v f (R, (s, Y)) =
        PressureStream.meanPressure d (ell s * a) (ell s * b) M (mul_lt_mul_of_pos_left hab hl)
          v F (R, (s, Y)) by
          rw [VariableGaugeMean.meanPressure_eq_fixed hab d M ell v f _ hl]
          exact PhysicalMeanDomain.meanPressure_fiberLocal d (ell s * a) (ell s * b) M
            (mul_lt_mul_of_pos_left hab hl) v f F s (fun _ _ => rfl) R Y) R)), IntegratedMeanBalances.constructed_pressure_moment (mul_pos hl ha)
    (mul_lt_mul_of_pos_left hab hl) hd v (VariableGaugeMean.freezeSlow_contDiff hU hsm hf : ContDiff ℝ ∞ F) (show RadialAlias.RadiallySupported (ell s * a) (ell s * b) F by
        intro p hn
        exact hs (p.1, (s, p.2.2)) hsm hn) (show PressureStream.TorusPeriodicLift F by
        intro R t Y k
        exact hp R s hsm Y k) s, hA, (show PressureStream.pressureMass F s = PressureStream.pressureMass f s by
        change (∫ R, PressureStream.torusAverage F (R, s)) = _
        rw [hA]
        rfl), rho_second_moment_scale hl hab]
  unfold basePressureCoefficient
  ring

@[simp] theorem reconstructState_gr g
    c (u : State (PressureStream.Lift S)) :
    (VariableGaugeMean.reconstructState g c u).gr c = u.gr c := rfl

@[simp] theorem reconstructState_idempotent g
    c (u : State (PressureStream.Lift S)) :
    VariableGaugeMean.reconstructState g c (VariableGaugeMean.reconstructState g c u) =
      VariableGaugeMean.reconstructState g c u := rfl

end GeneralGauge

section SimilarityCoefficient

end SimilarityCoefficient

/-! ## Local integration on a genuine open slow region -/

section LocalIntegration

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

open StateMomentBalances

/-- Local smoothness, compact radial support, and true torus periodicity of a
field. These are regularity hypotheses, not a moment equation. -/
structure LocalField (a b : ℝ) (U : Set S) (f : ScalarField (PressureStream.Lift S)) : Prop where
  smooth : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U)
  supported : ∀ n, PhysicalMeanDomain.SupportedOn a b U (f n)
  periodic : ∀ n, PhysicalMeanDomain.PeriodicOn U (f n)

theorem LocalField.add {a b} {U} {f g : ScalarField (PressureStream.Lift S)}
    (hf : LocalField a b U f) (hg : LocalField a b U g) : LocalField a b U (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), ?_, ?_⟩
  · intro n x hx hn
    by_cases h : f n x = 0
    · apply hg.supported n x hx
      simpa [Pi.add_apply, h, zero_add] using hn
    · exact hf.supported n x hx h
  · intro n R s hs Y k
    exact congrArg₂ (· + ·) (hf.periodic n R s hs Y k) (hg.periodic n R s hs Y k)

noncomputable def localizeFamily (χ : S → ℝ) (f : ScalarField (PressureStream.Lift S)) :
    ScalarField (PressureStream.Lift S) := fun n => PhysicalMeanDomain.localize χ (f n)

theorem LocalField.localize {a b} {U} (hU : IsOpen U)
    {f} (hf : LocalField a b U f)
    {χ : S → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) :
    DefectIncrementBounds.Shell a b (localizeFamily χ f) :=
  ⟨fun n => PhysicalMeanDomain.localize_smooth hU hχ hs (hf.smooth n),
    fun n => PhysicalMeanDomain.localize_supported hs (hf.supported n)⟩

theorem LocalField.localize_periodic {a b} {U}
    {f} (hf : LocalField a b U f)
    {χ : S → ℝ} (hs : tsupport χ ⊆ U) n :
    PressureStream.TorusPeriodicLift (localizeFamily χ f n) :=
  PhysicalMeanDomain.localize_periodic hs (hf.periodic n)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem radialMoment_fiber_congr k {f g}
    n (s : S) (he : ∀ R Y, f n (R, (s, Y)) = g n (R, (s, Y))) :
    radialMoment k f n s = radialMoment k g n s := by
  rw [state_radialMoment_eq, state_radialMoment_eq]
  apply integral_congr_ae
  filter_upwards [] with R
  exact congrArg (R ^ k * ·) (PressureStream.torusAverage_congr_slice (R, s) (he R))

omit [NormedSpace ℝ S] in
theorem radialMoment_fiber_germ k {f g}
    n {s : S} (he : PhysicalMeanDomain.FiberGerm s (f n) (g n)) :
    radialMoment k f n =ᶠ[𝓝 s] radialMoment k g n := by
  filter_upwards [he] with t ht
  exact radialMoment_fiber_congr k n t ht

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem radialMoment_localize k χ f
    n (s : S) :
    radialMoment k (localizeFamily χ f) n s =
      χ s * radialMoment k f n s := by
  rw [state_radialMoment_eq, state_radialMoment_eq]
  change IntegratedMeanBalances.moment k (fun R => PressureStream.torusAverage
    (localizeFamily χ f n) (R, s)) = _
  simp [(fun R ↦ show PressureStream.torusAverage (localizeFamily χ f n) (R, s) =
      χ s * PressureStream.torusAverage (f n) (R, s) by
      rw [← AuxiliaryAverage.average_const_mul]
      exact PressureStream.torusAverage_congr_slice (R, s) (fun _ => rfl))]
  exact IntegratedMeanBalances.moment_const_mul k (χ s) _

theorem dr_eventuallyEq (o : MeanIncrementBounds.Operators (PressureStream.Lift S))
    {f g : ScalarField (PressureStream.Lift S)} {n} {x}
    (he : f n =ᶠ[𝓝 x] g n) : o.dr f n =ᶠ[𝓝 x] o.dr g n := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  simp [MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative, hy]

theorem dz_eventuallyEq (o : MeanIncrementBounds.Operators (PressureStream.Lift S))
    {f g : ScalarField (PressureStream.Lift S)} {n} {x}
    (he : f n =ᶠ[𝓝 x] g n) : o.dz f n =ᶠ[𝓝 x] o.dz g n := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  simp [MeanIncrementBounds.Operators.dz, hy]

structure LocalFluxInputs (a b : ℝ) (U : Set S)
    (u R Z T : ScalarField (PressureStream.Lift S)) : Prop where
  velocity : LocalField a b U u
  radial : LocalField a b U R
  axial : LocalField a b U Z
  stress : LocalField a b U T

omit [NormedSpace ℝ S] in
theorem localize_fiber_germ {s} {χ} (hχ : χ =ᶠ[𝓝 s] fun _ => 1)
    (f : ScalarField (PressureStream.Lift S)) n :
    PhysicalMeanDomain.FiberGerm s (localizeFamily χ f n) (f n) := by
  filter_upwards [hχ] with t ht
  intro R Y
  simp [localizeFamily, PhysicalMeanDomain.localize, ht, one_smul]

omit [NormedSpace ℝ S] in
theorem localize_zero_moment {U} {χ}
    (hχ : tsupport χ ⊆ U) e {u : ScalarField (PressureStream.Lift S)}
    (hmass : ∀ n s, s ∈ U → radialMoment e u n s = 0) :
    radialMoment e (localizeFamily χ u) = 0 := by
  funext n s
  rw [radialMoment_localize]
  by_cases hc : χ s = 0
  · simp [hc]
  · rw [hmass n s (hχ (subset_tsupport χ hc)), mul_zero]
    rfl

variable [FiniteDimensional ℝ S]

theorem exists_slow_cutoff {U} (hU : IsOpen U) {s} (hs : s ∈ U) :
    ∃ χ : S → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧ χ =ᶠ[𝓝 s] fun _ => 1 := by
  obtain ⟨χ, hc, hcs, _, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hs
    (f := fun _ => (1 : ℝ)) contDiffOn_const
  refine ⟨χ, hc, hcs, ?_⟩
  filter_upwards [he] with t ht
  simpa [PhysicalMeanDomain.localize, smul_eq_mul, mul_one] using ht 0 0

omit [FiniteDimensional ℝ S] in
theorem LocalFluxInputs.localize {a b} {U} (hU : IsOpen U)
    {u R Z T} (H : LocalFluxInputs a b U u R Z T)
    {χ : S → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) :
    FluxInputs a b (localizeFamily χ u) (localizeFamily χ R)
      (localizeFamily χ Z) (localizeFamily χ T) :=
  ⟨H.velocity.localize hU hχ hs, H.radial.localize hU hχ hs,
    H.axial.localize hU hχ hs, H.stress.localize hU hχ hs,
    H.velocity.localize_periodic hs, H.radial.localize_periodic hs,
    H.axial.localize_periodic hs, H.stress.localize_periodic hs⟩

omit [FiniteDimensional ℝ S] in
theorem residual_moment_localize (o : MeanIncrementBounds.Operators (PressureStream.Lift S))
    e d k {s} {χ} (hχ : χ =ᶠ[𝓝 s] fun _ => 1)
    u R Z T n :
    radialMoment e (fluxResidual o d k
      (localizeFamily χ u) (localizeFamily χ R) (localizeFamily χ Z) (localizeFamily χ T)) n s =
      radialMoment e (fluxResidual o d k u R Z T) n s := by
  apply radialMoment_fiber_congr
  intro r Y
  exact ((fun o
      (d k : ℝ) {u R Z T u' R' Z' T' : ScalarField (PressureStream.Lift S)}
      {n : ℕ} {x : PressureStream.Lift S}
      (hu : u n =ᶠ[𝓝 x] u' n) (hR : R n =ᶠ[𝓝 x] R' n)
      (hZ : Z n =ᶠ[𝓝 x] Z' n) (hT : T n =ᶠ[𝓝 x] T' n) ↦ show fluxResidual o d k u R Z T n =ᶠ[𝓝 x] fluxResidual o d k u' R' Z' T' n by
      have hdu := dr_eventuallyEq o hu
      filter_upwards [hu, hu.fderiv (𝕜 := ℝ), hR, hT, hdu, (dr_eventuallyEq o hdu), (dz_eventuallyEq o (dz_eventuallyEq o hu)), (dr_eventuallyEq o hR), (dr_eventuallyEq o hT), (dz_eventuallyEq o hZ)]
        with y hy hdy hRy hTy hE hA hF hB hC hD
      simp [fluxResidual, MeanIncrementBounds.Operators.time,
        MeanIncrementBounds.Operators.slowTime, MeanIncrementBounds.Operators.fastTime,
        MeanIncrementBounds.Operators.radialDiv, MeanIncrementBounds.Operators.viscosity,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
        hy, hdy, hRy, hTy, hE, hA, hF, hB, hC, hD]) o d k
    ((localize_fiber_germ hχ u n).eventuallyEq r Y)
    ((localize_fiber_germ hχ R n).eventuallyEq r Y)
    ((localize_fiber_germ hχ Z n).eventuallyEq r Y)
    ((localize_fiber_germ hχ T n).eventuallyEq r Y)).self_of_nhds

/-- All slow and radial derivatives are taken before integration. A compact
slow cutoff equals one on a whole neighborhood, so no moving-boundary terms
are omitted. -/
theorem local_angular_moment {a b} (ha : 0 < a) {U} (hU : IsOpen U)
    r ε fast z t (v : Plane)
    {u R Z T} (H : LocalFluxInputs a b U u R Z T)
    (hmass : ∀ n s, s ∈ U → radialMoment 2 u n s = 0)
    n {s : S} (hs : s ∈ U) :
    radialMoment 2
      (fluxResidual (nativeOperators r ε fast z t v) 2 1 u R Z T) n s =
      ε n * fderiv ℝ (radialMoment 2 Z n) s z := by
  obtain ⟨χ, hc, hcs, he⟩ := exists_slow_cutoff hU hs
  have hh := (fun {a b : ℝ} (ha : 0 < a)
      r (ε fast : ℕ → ℝ) (z t : S) v
      {u R Z T : ScalarField (PressureStream.Lift S)} (H : FluxInputs a b u R Z T)
      (hmass : radialMoment 2 u = 0) n s ↦ show radialMoment 2
        (fluxResidual (nativeOperators r ε fast z t v) 2 1 u R Z T) n s =
        ε n * fderiv ℝ (radialMoment 2 Z n) s z by
      rw [state_radialMoment_eq, (show averaged (fluxResidual (nativeOperators r ε fast z t v) 2 1 u R Z T) n =
          angularBalanceAlong (ε n) z t (averaged u n) (averaged R n) (averaged Z n) (averaged T n) by
          funext x
          rw [averaged_fluxResidual ha r ε fast z t v 2 1 H.velocity H.radial H.axial H.stress
            H.velocity_periodic H.radial_periodic H.axial_periodic H.stress_periodic, balance_angular]), integrated_angular_along (ε n) z t
        (averaged_radialShell H.velocity n) (averaged_radialShell H.radial n)
        (averaged_radialShell H.axial n) (averaged_radialShell H.stress n) (show IntegratedMeanBalances.radialMoment 2 (averaged u n) = 0 by
            funext q
            rw [← state_radialMoment_eq, hmass]
            rfl) s]
      rw [show IntegratedMeanBalances.radialMoment 2 (averaged Z n) =
        radialMoment 2 Z n from funext fun q => (state_radialMoment_eq 2 Z n q).symm]) ha r ε fast z t v (H.localize hU hc hcs)
    (localize_zero_moment hcs 2 hmass) n s
  rw [residual_moment_localize _ 2 2 1 he u R Z T n,
    (radialMoment_fiber_germ 2 n (localize_fiber_germ he Z n)).fderiv_eq] at hh
  exact hh

theorem local_axial_moment {a b} (ha : 0 < a) {U} (hU : IsOpen U)
    r ε fast z t (v : Plane)
    {u R Z T} (H : LocalFluxInputs a b U u R Z T)
    (hmass : ∀ n s, s ∈ U → radialMoment 1 u n s = 0)
    n {s : S} (hs : s ∈ U) :
    radialMoment 1
      (fluxResidual (nativeOperators r ε fast z t v) 1 0 u R Z T) n s =
      ε n * fderiv ℝ (radialMoment 1 Z n) s z := by
  obtain ⟨χ, hc, hcs, he⟩ := exists_slow_cutoff hU hs
  have hh := (fun {a b : ℝ} (ha : 0 < a)
      r (ε fast : ℕ → ℝ) (z t : S) v
      {u R Z T : ScalarField (PressureStream.Lift S)} (H : FluxInputs a b u R Z T)
      (hmass : radialMoment 1 u = 0) n s ↦ show radialMoment 1
        (fluxResidual (nativeOperators r ε fast z t v) 1 0 u R Z T) n s =
        ε n * fderiv ℝ (radialMoment 1 Z n) s z by
      rw [state_radialMoment_eq, (show averaged (fluxResidual (nativeOperators r ε fast z t v) 1 0 u R Z T) n =
          axialBalanceAlong (ε n) z t (averaged u n) (averaged R n) (averaged Z n) (averaged T n) by
          funext x
          rw [averaged_fluxResidual ha r ε fast z t v 1 0 H.velocity H.radial H.axial H.stress
            H.velocity_periodic H.radial_periodic H.axial_periodic H.stress_periodic, balance_axial]), integrated_axial_along (ε n) z t
        (averaged_radialShell H.velocity n) (averaged_radialShell H.radial n)
        (averaged_radialShell H.axial n) (averaged_radialShell H.stress n) (show IntegratedMeanBalances.radialMoment 1 (averaged u n) = 0 by
            funext q
            rw [← state_radialMoment_eq, hmass]
            rfl) s]
      rw [show IntegratedMeanBalances.radialMoment 1 (averaged Z n) =
        radialMoment 1 Z n from funext fun q => (state_radialMoment_eq 1 Z n q).symm]) ha r ε fast z t v (H.localize hU hc hcs)
    (localize_zero_moment hcs 1 hmass) n s
  rw [residual_moment_localize _ 1 1 0 he u R Z T n,
    (radialMoment_fiber_germ 1 n (localize_fiber_germ he Z n)).fderiv_eq] at hh
  exact hh

theorem LocalField.radialMoment_smooth {a b} {U} (hU : IsOpen U)
    {f : ScalarField (PressureStream.Lift S)} (hf : LocalField a b U f) e n :
    ContDiffOn ℝ ∞ (radialMoment e f n) U := (PhysicalMeanDomain.liftedPressureMass_contDiffOn hU ((contDiffOn_fst.pow e).mul (hf.smooth n) : ContDiffOn ℝ ∞ (fun x : PressureStream.Lift S => x.1 ^ e * f n x)
      (PhysicalMeanDomain.slowDomain U)) (show PhysicalMeanDomain.SupportedOn a b U
      (fun x : PressureStream.Lift S => x.1 ^ e * f n x) by
      intro x hx hn
      exact hf.supported n x hx (right_ne_zero_of_mul hn))).comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const) : ContDiffOn ℝ ∞ (fun s : S => ((0 : ℝ), (s, (0 : Plane)))) U) (fun s hs => hs)

theorem LocalField.radialMoment_add {a b} {U} (hU : IsOpen U)
    {f g} (hf : LocalField a b U f)
    (hg : LocalField a b U g) e n {s : S} (hs : s ∈ U) :
    radialMoment e (f + g) n s =
      radialMoment e f n s + radialMoment e g n s := by
  obtain ⟨χ, hc, hcs, he⟩ := exists_slow_cutoff hU hs
  have hh := congrFun (congrFun
    (DefectIncrementBounds.barMoment_add (hf.localize hU hc hcs) (hg.localize hU hc hcs) e) n) s
  change radialMoment e (localizeFamily χ f + localizeFamily χ g) n s =
    radialMoment e (localizeFamily χ f) n s +
    radialMoment e (localizeFamily χ g) n s at hh
  simpa [(show localizeFamily χ f + localizeFamily χ g = localizeFamily χ (f + g) by
      funext n x
      simp [localizeFamily, PhysicalMeanDomain.localize, mul_add]), radialMoment_localize, (he.self_of_nhds : χ s = 1), one_mul] using hh

end LocalIntegration

/-! ## The actual reconstructed state in a moving similarity shell -/

section MovingState

open StateMomentBalances LocalSignedRequest

/-- Regularity of an actual field on the moving physical shell. -/
structure MovingField {coord : ℝ} (U : SlowRegion coord) (a b : ℝ)
    (f : ScalarField Point) : Prop where
  smooth : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier)
  supported : ∀ n, VariableGaugeMean.SupportedGauge a b
    (VariableGaugeMean.qLength coord) U.carrier (f n)
  periodic : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n)

theorem MovingField.containing {coord a b c e} {U : SlowRegion coord}
    {f} (hf : MovingField U a b f)
    (hl : ∀ s ∈ U.carrier, c ≤ VariableGaugeMean.qLength coord s * a)
    (hr : ∀ s ∈ U.carrier, VariableGaugeMean.qLength coord s * b ≤ e) :
    LocalField c e U.carrier f := by
  refine ⟨hf.smooth, ?_, hf.periodic⟩
  intro n x hx hn
  exact ⟨(hl _ hx).trans (hf.supported n x hx hn).1,
    (hf.supported n x hx hn).2.trans (hr _ hx)⟩

theorem MovingField.radialMoment_smooth {coord a b} {U : SlowRegion coord}
    (ha : 0 < a) (hab : a < b) {f} (hf : MovingField U a b f)
    e n : ContDiffOn ℝ ∞ (radialMoment e f n) U.carrier := by
  obtain ⟨c, e', _, _, _, _, _, hl, hr, _⟩ := VariableGaugeMean.qLength_reference_bounds U ha hab
  exact (hf.containing hl hr).radialMoment_smooth U.isOpen e n

structure MovingFluxInputs {coord : ℝ} (U : SlowRegion coord) (a b : ℝ)
    (u R Z T : ScalarField Point) : Prop where
  velocity : MovingField U a b u
  radial : MovingField U a b R
  axial : MovingField U a b Z
  stress : MovingField U a b T

abbrev MovingAngularInputs {coord : ℝ} (U : SlowRegion coord) (a b : ℝ)
    (c : Context Point) (u : State Point) :=
  MovingFluxInputs U a b u.mean.angular (thetaRadialFlux c u) (thetaAxialFlux c u) c.virtualTheta

abbrev MovingAxialInputs {coord : ℝ} (U : SlowRegion coord) (a b : ℝ)
    (c : Context Point) (u : State Point) :=
  MovingFluxInputs U a b u.mean.axial (axialRadialFlux c u) (axialAxialFlux c u) c.virtualAxial

noncomputable def pressureRecipe (g : VariableGaugeMean.GaugeData Plane)
    (c : Context Point) (u : State Point) : ScalarField Point :=
  (VariableGaugeMean.reconstructState g c u).pressure

noncomputable def axialDebtPotential (g : VariableGaugeMean.GaugeData Plane)
    (c : Context Point) (u : State Point) : ScalarField Plane :=
  fun n s => axialDefect c u n s +
    pressureCoefficient g n s * pressureDefect c u n s

theorem pressureRecipe_movingField {coord} (U : SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    c u
    (hf : MovingField U g.radial.inner g.radial.outer (u.gr c)) :
    MovingField U g.radial.inner g.radial.outer (pressureRecipe g c u) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro n
  · change ContDiffOn ℝ ∞ (VariableGaugeMean.meanPressure g.radial.exponent g.radial.inner
          g.radial.outer (g.radial.frequency n) g.radial.inner_lt_outer (g.length n)
          g.radial.radialDirection (u.gr c n)) _
    rw [hg n]
    exact VariableGaugeMean.meanPressure_q_contDiffOn U ha g.radial.inner_lt_outer hd
      (g.radial.frequency n) g.radial.radialDirection (hf.smooth n) (hf.supported n)
  · change VariableGaugeMean.SupportedGauge _ _ _ _
          (VariableGaugeMean.meanPressure g.radial.exponent g.radial.inner g.radial.outer
            (g.radial.frequency n) g.radial.inner_lt_outer (g.length n) g.radial.radialDirection (u.gr c n))
    rw [hg n]
    exact VariableGaugeMean.meanPressure_q_supportedGauge U ha g.radial.inner_lt_outer hd
      (g.radial.frequency n) g.radial.radialDirection (hf.smooth n) (hf.supported n)
  · exact VariableGaugeMean.meanPressure_periodicOn g.radial.inner_lt_outer
          g.radial.exponent (g.radial.frequency n) (g.length n) g.radial.radialDirection (hf.periodic n)

theorem pressureRecipe_moment {coord} (U : SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    c u
    (hf : MovingField U g.radial.inner g.radial.outer (u.gr c))
    n {s : Plane} (hs : s ∈ U.carrier) :
    radialMoment 1 (pressureRecipe g c u) n s =
      -(1 / 2 : ℝ) * radialMoment 2 (u.gr c) n s +
      pressureCoefficient g n s * pressureDefect c u n s := by
  rw [state_radialMoment_eq, state_radialMoment_eq]
  simpa [pressureRecipe, VariableGaugeMean.reconstructState, averaged,
    IntegratedMeanBalances.radialMoment, pressureCoefficient,
    pressureDefect, radialMoment, pow_zero, one_mul] using (moving_pressure_moment (M := g.radial.frequency n) ha g.radial.inner_lt_outer hd (g.length n)
        g.radial.radialDirection U.isOpen (hf.smooth n) (show VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (g.length n)
      U.carrier (u.gr c n) by rw [hg n]; exact hf.supported n) (hf.periodic n) hs (show 0 < g.length n s by
            rw [hg n]
            exact VariableGaugeMean.qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs)))

theorem axial_flux_pressure_moment {coord} (U : SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (c : Context Point) (u : State Point)
    (hZ : MovingField U g.radial.inner g.radial.outer (axialAxialFlux c u))
    (hf : MovingField U g.radial.inner g.radial.outer (u.gr c))
    n {s : Plane} (hs : s ∈ U.carrier) :
    radialMoment 1 (axialAxialFlux c u + pressureRecipe g c u) n s =
      axialDebtPotential g c u n s := by
  obtain ⟨a, b, _, _, _, _, _, hl, hr, _⟩ :=
    VariableGaugeMean.qLength_reference_bounds U ha g.radial.inner_lt_outer
  rw [(hZ.containing hl hr).radialMoment_add U.isOpen
    ((pressureRecipe_movingField U g ha hd hg c u hf).containing hl hr) 1 n hs,
    pressureRecipe_moment U g ha hd hg c u hf n hs]
  simp [axialDebtPotential, axialDefect, Pi.sub_apply, Pi.smul_apply,
    axialAxialFlux]
  ring

end MovingState

/-! ## All variable-coefficient terms and the actual debt classes -/

section DebtClasses

open WeightedClasses LocalSignedRequest StateMomentBalances

theorem pressureCoefficient_smooth {coord} (U : SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane)
    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord) n :
    ContDiffOn ℝ ∞ (pressureCoefficient g n) U.carrier := by
  change ContDiffOn ℝ ∞ (basePressureCoefficient g.radial.inner g.radial.outer g.radial.inner_lt_outer * g.length n · ^ 2) _
  rw [hg n]
  exact contDiffOn_const.mul (((VariableGaugeMean.qLength_contDiffOn U.coord_pos U.coord_lt_one).mono
    (fun s hs => U.time_pos s hs)).pow 2)

end DebtClasses

/-! ## Removed physical bumps for the same actual residuals -/

section RemovedBumps

open WeightedClasses LocalSignedRequest StateMomentBalances

/-- The literal angular residual, its measured mass, and the removed physical
bump all refer to the same state and moving chart. -/
theorem state_angular_bump_improvedClass {coord a b} (U : SlowRegion coord)
    P {cL cR} hcL hcR
    (ha : 0 < a) (hab : a < b) r
    ε fast L hε hεone hL
    (z t v : Plane) (c : Context Point) u α
    (ho : c.operators = nativeOperators r ε fast z t v)
    (H : MovingAngularInputs U a b c u)
    (hmass : ∀ n s, s ∈ U.carrier → radialMoment 2 u.mean.angular n s = 0)
    (hD : UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
      (fun n x => thetaDefect c u n x.2.1)) :
    MeanClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) (α + 1)
      (fun n x => SignedStressPrimitive.physicalBump P 2 (SimilarityCoordinates.coordinateQ coord)
        (PressureStream.torusAverage (u.thetaResidual c n)) (x.1, x.2.1)) := by
  apply physicalBump_improvedClass_of_moment U P 2 hcL hcR ε L hε hεone hL
    (u.thetaResidual c) (thetaDefect c u) z α
    (H.axial.radialMoment_smooth ha hab 2 ·) hD
  intro n s hs
  change IntegratedMeanBalances.radialMoment 2 (averaged (u.thetaResidual c) n) s = _
  rw [← state_radialMoment_eq]
  exact (fun {coord a b : ℝ} (U : SlowRegion coord)
      (ha : 0 < a) (hab : a < b) r
      (ε fast : ℕ → ℝ) (z t v : Plane) c u
      (ho : c.operators = nativeOperators r ε fast z t v)
      (H : MovingAngularInputs U a b c u)
      (hmass : ∀ n s, s ∈ U.carrier → radialMoment 2 u.mean.angular n s = 0)
      n {s : Plane} (hs : s ∈ U.carrier) ↦ show radialMoment 2 (u.thetaResidual c) n s =
        ε n * fderiv ℝ (thetaDefect c u n) s z by
      obtain ⟨a', b', _, ha', _, _, _, hl, hr, _⟩ := VariableGaugeMean.qLength_reference_bounds U ha hab
      rw [(show u.thetaResidual c = fluxResidual (nativeOperators r ε fast z t v) 2 1
          u.mean.angular (thetaRadialFlux c u) (thetaAxialFlux c u) c.virtualTheta by
          simp [State.thetaResidual, MeanIncrementBounds.thetaResidual, fluxResidual,
            thetaRadialFlux, thetaAxialFlux, ho])]
      exact local_angular_moment ha' U.isOpen r ε fast z t v
        ⟨H.velocity.containing hl hr, H.radial.containing hl hr,
          H.axial.containing hl hr, H.stress.containing hl hr⟩ hmass n hs) U ha hab r ε fast z t v c u ho H hmass n hs

/-- Fixed-point version for the actual output of a temporal or rank stage,
whose constructor finishes with `reconstructState`. -/
theorem state_axial_bump_improvedClass {coord} (U : SlowRegion coord)
    P {cL cR} hcL hcR
    (g : VariableGaugeMean.GaugeData Plane) (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    ε fast L hε hεone hL
    (z t v : Plane) (c : Context Point) u α
    (ho : c.operators = nativeOperators g.radial ε fast z t v)
    (H : MovingAxialInputs U g.radial.inner g.radial.outer c u)
    (hf : MovingField U g.radial.inner g.radial.outer (u.gr c))
    (hfixed : VariableGaugeMean.reconstructState g c u = u)
    (hmass : ∀ n s, s ∈ U.carrier → radialMoment 1 u.mean.axial n s = 0)
    (hP : UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
      (fun n x => pressureDefect c u n x.2.1))
    (hZ : UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
      (fun n x => axialDefect c u n x.2.1)) :
    MeanClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) (α + 1)
      (fun n x => SignedStressPrimitive.physicalBump P 1 (SimilarityCoordinates.coordinateQ coord)
        (PressureStream.torusAverage (u.axialResidual c n)) (x.1, x.2.1)) := by
  simpa [hfixed] using (fun {coord : ℝ} (U : SlowRegion coord)
      (P : SignedStressPrimitive.Patch) {cL cR : ℝ} hcL hcR
      g (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
      (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
      (ε fast L : ℕ → ℝ) hε hεone hL
      (z t v : Plane) c u α
      (ho : c.operators = nativeOperators g.radial ε fast z t v)
      (H : MovingAxialInputs U g.radial.inner g.radial.outer c u)
      (hf : MovingField U g.radial.inner g.radial.outer (u.gr c))
      (hmass : ∀ n s, s ∈ U.carrier → radialMoment 1 u.mean.axial n s = 0)
      (hP : UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
        (fun n x => pressureDefect c u n x.2.1))
      (hZ : UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
        (fun n x => axialDefect c u n x.2.1)) ↦ show MeanClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) (α + 1)
        (fun n x => SignedStressPrimitive.physicalBump P 1 (SimilarityCoordinates.coordinateQ coord)
          (PressureStream.torusAverage ((VariableGaugeMean.reconstructState g c u).axialResidual c n))
          (x.1, x.2.1)) by
      apply physicalBump_improvedClass_of_moment U P 1 hcL hcR ε L hε hεone hL
        ((VariableGaugeMean.reconstructState g c u).axialResidual c) (axialDebtPotential g c u) z α
        ((fun {coord : ℝ} (U : SlowRegion coord)
          g (ha : 0 < g.radial.inner)
          (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
          c u
          (hZ : MovingField U g.radial.inner g.radial.outer (axialAxialFlux c u))
          (hf : MovingField U g.radial.inner g.radial.outer (u.gr c)) n ↦ show ContDiffOn ℝ ∞ (axialDebtPotential g c u n) U.carrier by
            exact ((hZ.radialMoment_smooth ha g.radial.inner_lt_outer 1 n).sub
                ((hf.radialMoment_smooth ha g.radial.inner_lt_outer 2 n).const_smul (1 / 2 : ℝ))).add
              ((pressureCoefficient_smooth U g hg n).mul
                (hf.radialMoment_smooth ha g.radial.inner_lt_outer 0 n))) U g ha hg c u H.axial hf)
        ((fun {coord : ℝ} (U : SlowRegion coord)
          (P : SignedStressPrimitive.Patch) {cL cR : ℝ} hcL hcR
          (ε L : ℕ → ℝ) hε hεone hL
          g
          (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
          c u α
          (hP : UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
            (fun n x => pressureDefect c u n x.2.1))
          (hZ : UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
            (fun n x => axialDefect c u n x.2.1)) ↦ show UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) α
            (fun n x => axialDebtPotential g c u n x.2.1) by
            have hc := ((fun {coord : ℝ} (U : SlowRegion coord)
                P {cL cR : ℝ} hcL hcR
                (ε L : ℕ → ℝ) hε hεone hL
                g
                (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord) ↦ show UnweightedClass (movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL) 0
                  (fun n x => pressureCoefficient g n x.2.1) by
                have hq := qPower_unweighted U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL 1
                simp [Real.rpow_one] at hq
                apply MeanIncrementBounds.class_congr (hq.map ((ContinuousLinearMap.lsmul ℝ ℝ)
                    (basePressureCoefficient g.radial.inner g.radial.outer g.radial.inner_lt_outer)))
                intro n x hx
                have hs := ((movingStrip_domain U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL x).1 hx).1
                change pressureCoefficient g n x.2.1 =
                  basePressureCoefficient g.radial.inner g.radial.outer g.radial.inner_lt_outer *
                    SimilarityCoordinates.coordinateQ coord x.2.1
                exact (fun {coord : ℝ} U
                    g
                    (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
                    n {s : Plane} (hs : s ∈ U.carrier) ↦ show pressureCoefficient g n s =
                      basePressureCoefficient g.radial.inner g.radial.outer g.radial.inner_lt_outer *
                        SimilarityCoordinates.coordinateQ coord s by
                    unfold pressureCoefficient
                    rw [hg n]
                    unfold VariableGaugeMean.qLength
                    rw [Real.sq_sqrt (SimilarityCoordinates.coordinateQ_spec U.coord_pos U.coord_lt_one
                      (U.time_pos s hs)).1.le]) U g hg n hs) U P hcL hcR ε L hε hεone hL g hg).mul hP
            simp [one_mul, zero_add] at hc
            exact hZ.add hc) U P hcL hcR ε L hε hεone hL g hg c u α hP hZ)
      intro n s hs
      change IntegratedMeanBalances.radialMoment 1
        (averaged ((VariableGaugeMean.reconstructState g c u).axialResidual c) n) s = _
      rw [← state_radialMoment_eq]
      exact (fun {coord : ℝ} (U : SlowRegion coord)
          g (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
          (hg : ∀ n, g.length n = VariableGaugeMean.qLength coord)
          (ε fast : ℕ → ℝ) (z t v : Plane) c u
          (ho : c.operators = nativeOperators g.radial ε fast z t v)
          (H : MovingAxialInputs U g.radial.inner g.radial.outer c u)
          (hf : MovingField U g.radial.inner g.radial.outer (u.gr c))
          (hmass : ∀ n s, s ∈ U.carrier → radialMoment 1 u.mean.axial n s = 0)
          n {s : Plane} (hs : s ∈ U.carrier) ↦ show radialMoment 1 ((VariableGaugeMean.reconstructState g c u).axialResidual c) n s =
            ε n * fderiv ℝ (axialDebtPotential g c u n) s z by
          obtain ⟨a', b', _, ha', _, _, _, hl, hr, _⟩ :=
            VariableGaugeMean.qLength_reference_bounds U ha g.radial.inner_lt_outer
          have hh := local_axial_moment ha' U.isOpen g.radial ε fast z t v
            ⟨H.velocity.containing hl hr, H.radial.containing hl hr,
              (H.axial.containing hl hr).add ((pressureRecipe_movingField U g ha hd hg c u hf).containing hl hr), H.stress.containing hl hr⟩ hmass n hs
          rwa [(show (VariableGaugeMean.reconstructState g c u).axialResidual c =
              fluxResidual (nativeOperators g.radial ε fast z t v) 1 0
                u.mean.axial (axialRadialFlux c u) (axialAxialFlux c u + pressureRecipe g c u) c.virtualAxial by
              simp [VariableGaugeMean.reconstructState, State.axialResidual,
                fluxResidual, axialRadialFlux, axialAxialFlux,
                pressureRecipe, ho]
              rfl), ← (show radialMoment 1 (axialAxialFlux c u + pressureRecipe g c u) n =ᶠ[𝓝 s]
              axialDebtPotential g c u n by
              filter_upwards [U.isOpen.mem_nhds hs] with q hq
              exact axial_flux_pressure_moment U g ha hd hg c u H.axial hf n hq).fderiv_eq]) U g ha hd hg ε fast z t v c u ho H hf hmass n hs) U P hcL hcR g ha hd hg
    ε fast L hε hεone hL z t v c u α ho H hf hmass hP hZ

end RemovedBumps

end NavierStokes.GaugeMomentBalances
