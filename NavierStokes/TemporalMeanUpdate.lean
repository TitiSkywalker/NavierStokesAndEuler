module

public import NavierStokes.TorusAverages
public import NavierStokes.PressureStream
public import NavierStokes.UniformFourierAlias
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Conv
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.ChartScales
public import NavierStokes.ParametricTorusInverse
public import NavierStokes.SmoothFamilyTorusInverse
open Complex

@[expose] public section

/-!
# The exact temporal mean update

The native-to-absolute inverse identity is derived from the actual covering
map, Fourier coefficients, and uniqueness for the zero-mean periodic
directional equation. Band factors remain explicit.
-/

noncomputable section

namespace NavierStokes.TemporalMeanUpdate

open Set Filter MeasureTheory Function
open TorusInverse
open scoped Topology ContDiff BigOperators Interval

private theorem nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

noncomputable def partialY (f : Plane → ℂ) (z : Plane) : ℂ := fderiv ℝ f z (0, 1)
noncomputable def timeDerivative (f : Plane → ℂ) (z : Plane) : ℂ :=
  fderiv ℝ f z (vector .temporal)

theorem partialY_smooth {f} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialY f) :=
  (ContinuousLinearMap.apply ℝ ℂ (0, 1)).contDiff.comp (hf.fderiv_right (by simp))

theorem coefficient_const_mul c f k :
    SmoothFourierData.coefficient (c * f ·) k = c * SmoothFourierData.coefficient f k := by simp [SmoothFourierData.coefficient, SmoothFourierData.unitCoeff_const_mul]

/-- Fourier differentiation, including the zero first frequency. -/
theorem coefficient_partialX {f} (hf : ContDiff ℝ ∞ f)
    (hp : SmoothFourierData.UnitPeriodic f) k :
    SmoothFourierData.coefficient (SmoothFourierData.partialX f) k =
      (omega * (k.1 : ℂ)) * SmoothFourierData.coefficient f k := by
  by_cases hk : k.1 = 0
  · have hi (y : ℝ) : SmoothFourierData.unitCoeff
        (fun x => SmoothFourierData.partialX f (x, y)) 0 = 0 := by
      rw [SmoothFourierData.unitCoeff_eq_integral]
      simp [neg_zero, fourier_zero, one_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => SmoothFourierData.hasDerivAt_slice ((hf.differentiable (by simp)) (x, y)))
        (((SmoothFourierData.partialX_smooth hf).continuous.comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)]
      rw [(show f (1, y) = f (0, y) by simpa using hp (0, y) (1, 0)), sub_self]
    simp [SmoothFourierData.coefficient, hk, hi, Int.cast_zero, mul_zero, zero_mul]
    simp [SmoothFourierData.unitCoeff_eq_integral]
  · have hA : omega * (k.1 : ℂ) ≠ 0 := mul_ne_zero omega_ne_zero (by exact_mod_cast hk)
    rw [SmoothFourierData.coefficient_partialX hf hp hk, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]

theorem swap_partialY {f} (hf : ContDiff ℝ ∞ f) :
    SmoothFourierData.swapFunction (partialY f) =
      SmoothFourierData.partialX (SmoothFourierData.swapFunction f) := by
  funext z
  let L : Plane →L[ℝ] Plane := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  change fderiv ℝ f (z.2, z.1) (0, 1) = fderiv ℝ (f ∘ L) z (1, 0)
  rw [(((hf.differentiable (by simp)) (z.2, z.1)).hasFDerivAt.comp z L.hasFDerivAt).fderiv]
  rfl

/-- The temporal Fourier symbol is the actual multiplier of the derivative. -/
theorem coefficient_timeDerivative {f} (hf : ContDiff ℝ ∞ f)
    (hp : SmoothFourierData.UnitPeriodic f) k :
    SmoothFourierData.coefficient (timeDerivative f) k =
      (omega * (symbol .temporal k : ℂ)) * SmoothFourierData.coefficient f k := by
  rw [(funext ((fun f z ↦ show timeDerivative f z = ((vector .temporal).1 : ℂ) * SmoothFourierData.partialX f z +
      ((vector .temporal).2 : ℂ) * partialY f z by
        conv_lhs => rw [timeDerivative, (show vector .temporal = (vector .temporal).1 • ((1, 0) : Plane) +
            (vector .temporal).2 • ((0, 1) : Plane) by ext <;> simp), map_add, map_smul, map_smul]
        simp [real_smul, SmoothFourierData.partialX, partialY]) f) : timeDerivative f = fun z => ((vector .temporal).1 : ℂ) * SmoothFourierData.partialX f z +
      ((vector .temporal).2 : ℂ) * partialY f z), (fun {f g : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      k ↦ show SmoothFourierData.coefficient (fun z => f z + g z) k =
        SmoothFourierData.coefficient f k + SmoothFourierData.coefficient g k by
      let K := SmoothFourierData.kernel k
      have hK : ContDiff ℝ ∞ K := ParametricTorusInverse.kernel_smooth k
      simp [SmoothFourierData.coefficient_eq_doubleIntegral]
      change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, K (x, y) * (f (x, y) + g (x, y))) = _
      simp_rw [(fun y ↦ show (∫ x in (0 : ℝ)..1, K (x, y) * (f (x, y) + g (x, y))) =
          (∫ x in (0 : ℝ)..1, K (x, y) * f (x, y)) + (∫ x in (0 : ℝ)..1, K (x, y) * g (x, y)) by
          simp_rw [mul_add]
          exact intervalIntegral.integral_add
            (((hK.mul hf).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
            (((hK.mul hg).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1))]
      exact intervalIntegral.integral_add ((TransportPrimitive.parameterIntegral_contDiff
          ((hK.mul hf).comp (contDiff_snd.prodMk contDiff_fst)) 0 1 : ContDiff ℝ ∞ (fun y => ∫ x in (0 : ℝ)..1, K (x, y) * f (x, y))).continuous.intervalIntegrable 0 1)
        ((TransportPrimitive.parameterIntegral_contDiff
            ((hK.mul hg).comp (contDiff_snd.prodMk contDiff_fst)) 0 1 : ContDiff ℝ ∞ (fun y => ∫ x in (0 : ℝ)..1, K (x, y) * g (x, y))).continuous.intervalIntegrable 0 1)) (contDiff_const.mul (SmoothFourierData.partialX_smooth hf))
    (contDiff_const.mul (partialY_smooth hf)), coefficient_const_mul, coefficient_const_mul,
    coefficient_partialX hf hp, (fun {f : Plane → ℂ} hf
      (hp : SmoothFourierData.UnitPeriodic f) k ↦ show SmoothFourierData.coefficient (partialY f) k =
        (omega * (k.2 : ℂ)) * SmoothFourierData.coefficient f k by
        rw [SmoothFourierData.coefficient_swap (partialY_smooth hf).continuous k, swap_partialY hf,
          coefficient_partialX (SmoothFourierData.swapFunction_smooth hf)
            (SmoothFourierData.swapFunction_periodic hp)]
        rw [← SmoothFourierData.coefficient_swap hf.continuous k]) hf hp]
  rw [(show (symbol .temporal k : ℂ) =
      (k.1 : ℂ) * ((vector .temporal).1 : ℂ) + (k.2 : ℂ) * ((vector .temporal).2 : ℂ) by exact_mod_cast symbol_formula .temporal k)]
  ring

/-- The actual integer covering as a continuous linear map. -/
noncomputable def coverLinear : Plane →L[ℝ] Plane :=
  ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ + (5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem coverLinear_apply z : coverLinear z = TorusAverages.covering z := by aesop

noncomputable def coverMap : ℕ → Plane →L[ℝ] Plane
  | 0 => ContinuousLinearMap.id ℝ Plane
  | n + 1 => coverLinear.comp (coverMap n)

theorem coverMap_eq_iterate n z :
    coverMap n z = TorusAverages.covering^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change coverLinear (coverMap n z) = _
      rw [coverLinear_apply, ih, iterate_succ_apply']

theorem coverMap_temporal n :
    coverMap n (vector .temporal) = ChartScales.Tg ^ n • vector .temporal := by
  induction n with
  | zero => simp [coverMap]
  | succ n ih =>
      change coverLinear (coverMap n (vector .temporal)) = _
      rw [ih, map_smul, (show coverLinear (vector .temporal) = ChartScales.Tg • vector .temporal by
          rw [coverLinear_apply]
          ext <;> dsimp [TorusAverages.covering, vector, ChartScales.Tg, SlotColoring.coverGrowth]
          · linarith [DiophantineGraph.sqrt_two_square]
          · ring), smul_smul, pow_succ]

theorem periodic_coverMap {f} (hp : SmoothFourierData.UnitPeriodic f) n :
    SmoothFourierData.UnitPeriodic (fun z => f (coverMap n z)) := by
  intro z k
  change f (coverMap n (z + ((k.1 : ℝ), (k.2 : ℝ)))) = f (coverMap n z)
  rw [map_add, (fun n k ↦ show coverMap n ((k.1 : ℝ), (k.2 : ℝ)) =
        (((DiophantineGraph.coveringFrequency^[n] k).1 : ℝ),
          ((DiophantineGraph.coveringFrequency^[n] k).2 : ℝ)) by
      induction n with
      | zero => rfl
      | succ n ih =>
          change coverLinear (coverMap n ((k.1 : ℝ), (k.2 : ℝ))) = _
          rw [ih, (fun k ↦ show coverLinear ((k.1 : ℝ), (k.2 : ℝ)) =
                (((DiophantineGraph.coveringFrequency k).1 : ℝ),
                  ((DiophantineGraph.coveringFrequency k).2 : ℝ)) by
              rw [coverLinear_apply]
              simp [TorusAverages.covering, DiophantineGraph.coveringFrequency]), iterate_succ_apply'])]
  exact hp _ _

noncomputable def absoluteInverse (f : Plane → ℂ) : Plane → ℂ :=
  directionalInverse .temporal (SmoothFourierData.coefficient f)

theorem absoluteInverse_smooth {f} (hf : ContDiff ℝ ∞ f)
    (hp : SmoothFourierData.UnitPeriodic f) : ContDiff ℝ ∞ (absoluteInverse f) :=
  contDiff_directionalInverse .temporal (SmoothFourierData.rapid_coefficient hf hp)

theorem absoluteInverse_periodic f :
    SmoothFourierData.UnitPeriodic (absoluteInverse f) := by
  intro z k
  exact directionalInverse_periodic .temporal (SmoothFourierData.coefficient f) z k.1 k.2

theorem absoluteInverse_zeroMean {f} (hf : ContDiff ℝ ∞ f)
    (hp : SmoothFourierData.UnitPeriodic f) : TorusAverages.squareAverage (absoluteInverse f) = 0 := by
  have ha := SmoothFourierData.rapid_coefficient hf hp
  let g : C(Torus, ℂ) := ⟨torusSeries (inverseCoeff .temporal (SmoothFourierData.coefficient f)),
    continuous_torusSeries (ha.inverseCoeff .temporal)⟩
  rw [← (show SmoothFourierData.torusLift g = absoluteInverse f by
      funext Y
      exact (series_eq_torusSeries (inverseCoeff .temporal (SmoothFourierData.coefficient f)) Y).symm), TorusAverages.squareAverage_torusLift]
  exact inverse_zero_mean .temporal ha

theorem absoluteInverse_solves {f} (hf : ContDiff ℝ ∞ f)
    (hp : SmoothFourierData.UnitPeriodic f) (hm : TorusAverages.squareAverage f = 0) :
    timeDerivative (absoluteInverse f) = f := by
  funext z
  exact SmoothFourierData.inverse_solves_smooth_periodic .temporal hf hp hm z

/-- The native chart prefactor, including the physical velocity rescaling. -/
noncomputable def chartPrefactor (h : ℝ) (n : ℕ) : ℝ :=
  (ChartScales.timeCoefficient h n)⁻¹

theorem chartPrefactor_pos h n : 0 < chartPrefactor h n := inv_pos.2 (ChartScales.timeCoefficient_pos h n)

/-- Finite initial bands are absorbed into an explicit constant. The native
indices are unchanged; the slow scale may be `max 1 (S n)`. -/
theorem chartPrefactor_bandBound_all {D} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : WeightedClasses.StripData D) h (hh : 0 ≤ h)
    (hs : ∀ n, ChartScales.S n ≤ s.slow n) :
    WeightedClasses.BandBound s 0 (chartPrefactor h) := by
  let A := ∑ i ∈ Finset.range 4, chartPrefactor h i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => (chartPrefactor_pos h i).le)
  have hK : 0 ≤ ChartScales.Tg + A := add_nonneg ChartScales.Tg_pos.le hA
  refine ⟨ChartScales.Tg + A, hK, 1, ?_⟩
  intro n
  simp only [Real.rpow_zero, mul_one, pow_one]
  by_cases hn : 4 ≤ n
  · exact ((fun h hh {n : ℕ} (hn : 4 ≤ n) ↦ show ‖chartPrefactor h n‖ ≤ ChartScales.Tg * ChartScales.S n by
      rw [Real.norm_eq_abs, abs_of_pos (chartPrefactor_pos h n)]
      exact ChartScales.timeCoefficient_inv_upper h hh hn) h hh hn).trans
      (mul_le_mul (le_add_of_nonneg_right hA) (hs n)
        (sq_nonneg (n : ℝ)) hK)
  · rw [Real.norm_eq_abs, abs_of_pos (chartPrefactor_pos h n)]
    exact (Finset.single_le_sum (fun i _ => (chartPrefactor_pos h i).le)
        (Finset.mem_range.2 (Nat.lt_of_not_ge hn)) : chartPrefactor h n ≤ A).trans ((le_add_of_nonneg_left ChartScales.Tg_pos.le).trans
      (le_mul_of_one_le_right hK (s.one_le_slow n)))

theorem meanClass_chartPrefactor_all {D E} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s} {α h} {f : ℕ → D → E}
    (hh : 0 ≤ h) (hs : ∀ n, ChartScales.S n ≤ s.slow n)
    (hf : WeightedClasses.MeanClass s α f) :
    WeightedClasses.MeanClass s α (fun n z => chartPrefactor h n • f n z) := by
  unfold WeightedClasses.MeanClass
  simpa [add_zero] using hf.band_smul (chartPrefactor_bandBound_all s h hh hs)

section CenteredSource

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Remove exactly the auxiliary torus average, retaining every slow parameter. -/
noncomputable def centered (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  f z - PressureStream.torusAverage f (z.1, z.2.1)

theorem centered_smooth {f : PressureStream.Lift S → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (centered f) :=
  hf.sub ((PressureStream.torusAverage_contDiff hf).comp
    (contDiff_fst.prodMk contDiff_snd.fst))

theorem centered_zeroMean {f} (hf : ContDiff ℝ ∞ f)
    (p : ℝ × S) : PressureStream.torusAverage (centered f) p = 0 := by
  change PressureStream.torusAverage (fun z => f z - PressureStream.torusAverage f (z.1, z.2.1)) p = 0
  rw [PressureStream.torusAverage_sub_slow hf, sub_self]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem centered_periodic {f : PressureStream.Lift S → ℝ}
    (hp : PressureStream.TorusPeriodicLift f) : PressureStream.TorusPeriodicLift (centered f) := by
  intro r s Y k
  simp [centered]
  have he := hp r s Y k
  dsimp at he
  rw [he]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem centered_supported {a b} {f : PressureStream.Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (centered f) := by
  intro z hz
  by_contra hA
  exact hz (by simp [centered, (show f z = 0 by
      by_contra hn
      exact hA (hs hn)), (show PressureStream.torusAverage f (z.1, z.2.1) = 0 by
      by_contra hn
      exact hA (PressureStream.torusAverage_supported hs hn))])

end CenteredSource

section FamilyInverse

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The source in joint slow-parameter/torus coordinates, with the real
source embedded isometrically in the complex Fourier construction. -/
noncomputable def sourceToFamily (f : PressureStream.Lift S → ℝ)
    (z : (ℝ × S) × Plane) : ℂ := f (z.1.1, (z.1.2, z.2))

theorem sourceToFamily_smooth {f : PressureStream.Lift S → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sourceToFamily f) :=
  ofRealCLM.contDiff.comp
    (hf.comp (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).toContinuousLinearEquiv.contDiff)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sourceToFamily_periodic {f : PressureStream.Lift S → ℝ}
    (hp : PressureStream.TorusPeriodicLift f) : SmoothFamilyTorusInverse.Periodic (sourceToFamily f) := by
  intro p Y k
  exact congrArg ofReal (hp p.1 p.2 Y k)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sourceToFamily_mean f (p : ℝ × S) :
    SmoothFamilyTorusInverse.mean (sourceToFamily f) p =
      (PressureStream.torusAverage f p : ℂ) := by simp [SmoothFamilyTorusInverse.mean_eq_integral, sourceToFamily, PressureStream.torusAverage, PressureStream.torusInner, ← intervalIntegral.integral_ofReal]

/-- The actual normalized temporal Fourier inverse on a real joint family. -/
noncomputable def temporalInverse (f : PressureStream.Lift S → ℝ)
    (z : PressureStream.Lift S) : ℝ :=
  (SmoothFamilyTorusInverse.inverse .temporal (sourceToFamily f) ((z.1, z.2.1), z.2.2)).re

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem temporalInverse_periodic (f : PressureStream.Lift S → ℝ) :
    PressureStream.TorusPeriodicLift (temporalInverse f) := by
  intro r s Y k
  exact congrArg re
    (SmoothFamilyTorusInverse.inverse_periodic .temporal (sourceToFamily f) (r, s) Y k)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem temporalInverse_supported {a b} {f : PressureStream.Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (temporalInverse f) := by
  intro z hz
  by_contra hn
  exact hz (by simp [temporalInverse, (SmoothFamilyTorusInverse.inverse_preserves_parameter_support .temporal
      (sourceToFamily f) (Prod.fst ⁻¹' Icc a b) (show ∀ p, p ∉ Prod.fst ⁻¹' Icc a b → ∀ Y,
        sourceToFamily f (p, Y) = 0 by
          intro p hp Y
          simp [sourceToFamily, (show f (p.1, (p.2, Y)) = 0 by
              by_contra hn
              exact hp (hs hn)), ofReal_zero]) (z.1, z.2.1) hn z.2.2), zero_re])

variable [FiniteDimensional ℝ S]

theorem temporalInverse_smooth {f : PressureStream.Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : PressureStream.TorusPeriodicLift f) : ContDiff ℝ ∞ (temporalInverse f) :=
  (reCLM.contDiff.comp (SmoothFamilyTorusInverse.inverse_smooth .temporal
    (sourceToFamily_smooth hf) (sourceToFamily_periodic hp))).comp
    (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).symm.toContinuousLinearEquiv.contDiff

/-- The real joint inverse solves the genuine Fréchet directional equation. -/
theorem temporalInverse_solves {f} (hf : ContDiff ℝ ∞ f)
    (hp : PressureStream.TorusPeriodicLift f)
    (hm : ∀ p, PressureStream.torusAverage f p = 0) (z : PressureStream.Lift S) :
    PressureStream.graphDz ((0 : S), vector .temporal) (temporalInverse f) z = f z := by
  have hfs := sourceToFamily_smooth hf
  have hps := sourceToFamily_periodic hp
  let q : (ℝ × S) × Plane := ((z.1, z.2.1), z.2.2)
  let L := (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD := (reCLM.hasFDerivAt.comp q
    ((((SmoothFamilyTorusInverse.inverse_smooth .temporal hfs hps).differentiable (by simp)) q).hasFDerivAt)).comp z L.hasFDerivAt
  change HasFDerivAt (temporalInverse f) _ z at hD
  rw [PressureStream.graphDz, hD.fderiv]
  change (fderiv ℝ (SmoothFamilyTorusInverse.inverse .temporal (sourceToFamily f)) q
    (0, vector .temporal)).re = f z
  have he := congrFun (SmoothFamilyTorusInverse.inverse_solves .temporal hfs hps (show SmoothFamilyTorusInverse.ZeroMean (sourceToFamily f) by
      intro p
      rw [sourceToFamily_mean, hm p, ofReal_zero])) q
  change fderiv ℝ (SmoothFamilyTorusInverse.inverse .temporal (sourceToFamily f)) q
    (0, vector .temporal) = sourceToFamily f q at he
  rw [he]
  rfl

end FamilyInverse

section ExactUpdate

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ S] in
/-- Fiberwise native-to-absolute covariance for the actual real family inverse. -/
theorem temporalInverse_coverMap {f}
    (hf : ContDiff ℝ ∞ f) (hp : PressureStream.TorusPeriodicLift f)
    (hm : ∀ p, PressureStream.torusAverage f p = 0) n (z : PressureStream.Lift S) :
    temporalInverse (fun p => f (p.1, (p.2.1, coverMap n p.2.2))) z =
      (ChartScales.Tg ^ n)⁻¹ * temporalInverse f (z.1, (z.2.1, coverMap n z.2.2)) := by
  let q : Plane → ℂ := fun Y => sourceToFamily f ((z.1, z.2.1), Y)
  have hq : ContDiff ℝ ∞ q := SmoothFamilyTorusInverse.slice_smooth (sourceToFamily_smooth hf) _
  change (absoluteInverse (fun Y => q (coverMap n Y)) z.2.2).re =
    (ChartScales.Tg ^ n)⁻¹ * (absoluteInverse q (coverMap n z.2.2)).re
  rw [(fun {f : Plane → ℂ} hf
   (hp : SmoothFourierData.UnitPeriodic f) (hm : TorusAverages.squareAverage f = 0) ↦ show absoluteInverse (fun z => f (coverMap n z)) =
   fun z => (ChartScales.Tg ^ n)⁻¹ • absoluteInverse f (coverMap n z) by
      have hfc : ContDiff ℝ ∞ (fun z => f (coverMap n z)) := hf.comp (coverMap n).contDiff
      have hpc := periodic_coverMap hp n
      have hi := absoluteInverse_smooth hf hp
      have hip := absoluteInverse_periodic f
      have hA : ContDiff ℝ ∞ (fun z => (ChartScales.Tg ^ n)⁻¹ • absoluteInverse f (coverMap n z)) :=
        (hi.comp (coverMap n).contDiff).const_smul _
      apply (fun {f g : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
          (hpf : SmoothFourierData.UnitPeriodic f) (hpg : SmoothFourierData.UnitPeriodic g)
          (hD : timeDerivative f = timeDerivative g)
          (hm : TorusAverages.squareAverage f = TorusAverages.squareAverage g) ↦ show f = g by
          funext z
          rw [← SmoothFourierData.series_coefficient hf hpf z,
            ← SmoothFourierData.series_coefficient hg hpg z, (show SmoothFourierData.coefficient f = SmoothFourierData.coefficient g by
                funext k
                by_cases hk : k = 0
                · grind [SmoothFourierData.coefficient_zero_eq_integral, TorusAverages.squareAverage]
                · have he := congrArg (SmoothFourierData.coefficient · k) hD
                  rw [coefficient_timeDerivative hf hpf, coefficient_timeDerivative hg hpg] at he
                  exact mul_left_cancel₀ (mul_ne_zero omega_ne_zero
                    (ofReal_ne_zero.2 (symbol_ne_zero .temporal hk))) he)]) (absoluteInverse_smooth hfc hpc) hA
        (absoluteInverse_periodic _) (fun z k => congrArg ((ChartScales.Tg ^ n)⁻¹ • ·)
          (periodic_coverMap hip n z k))
      · rw [absoluteInverse_solves hfc hpc (show TorusAverages.squareAverage (fun z => f (coverMap n z)) = 0 by
          simp_rw [coverMap_eq_iterate]
          exact (TorusAverages.squareAverage_covering_iterate hf.continuous hp n).trans hm)]
        funext z
        have hs := (((hi.comp (coverMap n).contDiff).differentiable (by simp)) z).hasFDerivAt.fun_const_smul
          ((ChartScales.Tg ^ n)⁻¹)
        simp only [comp_def] at hs
        symm
        rw [timeDerivative, hs.fderiv]
        change (ChartScales.Tg ^ n)⁻¹ • timeDerivative (fun x => absoluteInverse f (coverMap n x)) z = _
        rw [(fun {f : Plane → ℂ} hf n z ↦ show timeDerivative (fun x => f (coverMap n x)) z =
            ChartScales.Tg ^ n • timeDerivative f (coverMap n z) by
            have hd := ((hf.differentiable (by simp)) (coverMap n z)).hasFDerivAt.comp z
              (coverMap n).hasFDerivAt
            simp only [comp_def] at hd
            rw [timeDerivative, hd.fderiv]
            change fderiv ℝ f (coverMap n z) (coverMap n (vector .temporal)) = _
            rw [coverMap_temporal, map_smul]
            rfl) hi, absoluteInverse_solves hf hp hm, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero _ ChartScales.Tg_pos.ne'), one_smul]
      · rw [absoluteInverse_zeroMean hfc hpc]
        simp only [TorusAverages.squareAverage, intervalIntegral.integral_smul]
        change 0 = (ChartScales.Tg ^ n)⁻¹ • TorusAverages.squareAverage
          (fun z => absoluteInverse f (coverMap n z))
        simp_rw [coverMap_eq_iterate]
        rw [TorusAverages.squareAverage_covering_iterate hi.continuous hip n,
          absoluteInverse_zeroMean hf hp, smul_zero]) hq (sourceToFamily_periodic hp _ : SmoothFourierData.UnitPeriodic q) (show TorusAverages.squareAverage q = 0 by
              change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
                sourceToFamily f ((z.1, z.2.1), (x, y))) = 0
              rw [← SmoothFamilyTorusInverse.mean_eq_integral, sourceToFamily_mean, hm, ofReal_zero])]
  simp only [real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero]

/-- The desired angular or axial mean increment in its native chart. -/
noncomputable def desiredIncrement (h : ℝ) (n : ℕ) (f : PressureStream.Lift S → ℝ)
    (z : PressureStream.Lift S) : ℝ :=
  -chartPrefactor h n * temporalInverse (centered f) z

/-- The actual fast-time derivative, including its chart coefficient. -/
noncomputable def fastDerivative (h : ℝ) (n : ℕ) (f : PressureStream.Lift S → ℝ)
    (z : PressureStream.Lift S) : ℝ :=
  ChartScales.timeCoefficient h n * PressureStream.graphDz ((0 : S), vector .temporal) f z

theorem desiredIncrement_smooth h n {f : PressureStream.Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : PressureStream.TorusPeriodicLift f) :
    ContDiff ℝ ∞ (desiredIncrement h n f) :=
  contDiff_const.mul (temporalInverse_smooth (centered_smooth hf) (centered_periodic hp))

theorem desiredIncrement_zeroMean h n {f}
    (hf : ContDiff ℝ ∞ f) (hp : PressureStream.TorusPeriodicLift f) (p : ℝ × S) :
    PressureStream.torusAverage (desiredIncrement h n f) p = 0 := by
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
    -chartPrefactor h n * temporalInverse (centered f) (p.1, (p.2, (x, y)))) = 0
  simp_rw [intervalIntegral.integral_const_mul]
  change -chartPrefactor h n * PressureStream.torusAverage (temporalInverse (centered f)) p = 0
  rw [(fun {f : PressureStream.Lift S → ℝ} hf
      (hp : PressureStream.TorusPeriodicLift f) p ↦ show PressureStream.torusAverage (temporalInverse f) p = 0 by
      have hm := SmoothFamilyTorusInverse.inverse_zeroMean .temporal
        (sourceToFamily_smooth hf) (sourceToFamily_periodic hp) p
      rw [SmoothFamilyTorusInverse.mean_eq_integral] at hm
      change TorusAverages.squareAverage
        (fun Y => (SmoothFamilyTorusInverse.inverse .temporal (sourceToFamily f) (p, Y)).re) = 0
      have hs : ContDiff ℝ ∞ (fun Y => SmoothFamilyTorusInverse.inverse .temporal (sourceToFamily f) (p, Y)) :=
        SmoothFamilyTorusInverse.slice_smooth (SmoothFamilyTorusInverse.inverse_smooth .temporal
            (sourceToFamily_smooth hf) (sourceToFamily_periodic hp)) p
      rw [(fun {f : Plane → ℂ} hf ↦ show TorusAverages.squareAverage (fun z => (f z).re) = (TorusAverages.squareAverage f).re by
          unfold TorusAverages.squareAverage
          simp_rw [show ∀ y, (∫ x in (0 : ℝ)..1, (f (x, y)).re) =
              (∫ x in (0 : ℝ)..1, f (x, y)).re from fun y => (fun y ↦ (reCLM.intervalIntegral_comp_comm ((fun y ↦ ((hf.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1 : IntervalIntegrable (fun x => f (x, y)) volume 0 1)) y) : (∫ x in (0 : ℝ)..1, (f (x, y)).re) =
              (∫ x in (0 : ℝ)..1, f (x, y)).re)) y]
          exact reCLM.intervalIntegral_comp_comm ((TransportPrimitive.parameterIntegral_contDiff
              (hf.comp (contDiff_snd.prodMk contDiff_fst)) 0 1 : ContDiff ℝ ∞ (fun y => ∫ x in (0 : ℝ)..1, f (x, y))).continuous.intervalIntegrable 0 1)) hs]
      exact (congrArg re hm).trans rfl) (centered_smooth hf) (centered_periodic hp), mul_zero]

end ExactUpdate

section NativePullback

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def pullbackCover (i : ℕ) (f : PressureStream.Lift S → ℝ)
    (z : PressureStream.Lift S) : ℝ := f (z.1, (z.2.1, coverMap i z.2.2))

theorem torusAverage_pullbackCover i {f}
    (hf : ContDiff ℝ ∞ f) (hp : PressureStream.TorusPeriodicLift f) (p : ℝ × S) :
    PressureStream.torusAverage (pullbackCover i f) p = PressureStream.torusAverage f p := by
  change TorusAverages.squareAverage (fun Y => f (p.1, (p.2, coverMap i Y))) =
    TorusAverages.squareAverage (fun Y => f (p.1, (p.2, Y)))
  simp_rw [coverMap_eq_iterate]
  exact TorusAverages.squareAverage_covering_iterate_real
    (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (hp p.1 p.2) i

end NativePullback

section AxialReconstruction

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

noncomputable def axialPotential (d a b M : ℝ) (v : Plane) (h : ℝ) (n : ℕ)
    (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  PressureStream.streamPotential d a b M ((0 : S), v) (desiredIncrement h n f)

noncomputable def axialUpdate (d a b M : ℝ) (v : Plane) (h : ℝ) (n : ℕ)
    (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : S), v)
    (axialPotential d a b M v h n f)

noncomputable def radialUpdate (d a b M : ℝ) (v : Plane) (w : S × Plane) (h : ℝ) (n : ℕ)
    (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  PressureStream.streamBeta w (axialPotential d a b M v h n f)

/-- The retained compactification alias, with its physical `1/r` factor. -/
noncomputable def axialAlias (d a b M : ℝ) (v : Plane) (h : ℝ) (n : ℕ)
    (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  PressureStream.divideRadius (RadialPullback.physicalAlias d a b M ((0 : S), v)
    (PressureStream.weightedSource (desiredIncrement h n f)))

end AxialReconstruction

section WeightedStream

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

end WeightedStream

section AliasPullback

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end AliasPullback

section WeightedTemporal

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

end WeightedTemporal

section PhysicalAliasSuperflat

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ S] [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem normalizeSource_periodic d a {g : PressureStream.Lift S → ℝ}
    (hp : PressureStream.TorusPeriodicLift g) :
    PressureStream.TorusPeriodicLift (RadialPullback.normalizeSource d a g) := by
  intro r s Y k
  dsimp [RadialPullback.normalizeSource, RadialPullback.liftChart]
  have he := hp (RadialPullback.inverseChart d a r) s Y k
  dsimp at he
  rw [he]

omit [FiniteDimensional ℝ S] [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem normalizeSource_torusAverage d a (g : PressureStream.Lift S → ℝ) p :
    PressureStream.torusAverage (RadialPullback.normalizeSource d a g) p =
      RadialPullback.sourceMultiplier d a p.1 *
        PressureStream.torusAverage g (RadialPullback.inverseChart d a p.1, p.2) := by simp [PressureStream.torusAverage, PressureStream.torusInner, RadialPullback.normalizeSource, RadialPullback.liftChart, smul_eq_mul, intervalIntegral.integral_const_mul]

omit [FiniteDimensional ℝ S] [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem timeCoefficient_norm_le_one {h} (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    ‖ChartScales.timeCoefficient h n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (ChartScales.timeCoefficient_pos h n)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact (ChartScales.timeCoefficient_bounds h hh hn).2.trans
    (by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (show 1 ≤ ChartScales.S n by dsimp [ChartScales.S]; nlinarith))

end PhysicalAliasSuperflat

section InteriorAliasClass

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem interiorCutoff_deriv_zero_left {a b U} (hab : a < b)
    (hU : U < (2 * a + b) / 3) : deriv (TransportPrimitive.interiorCutoff a b) U = 0 := ((hasDerivAt_const U (0 : ℝ)).congr_of_eventuallyEq (show TransportPrimitive.interiorCutoff a b =ᶠ[𝓝 U] (fun _ => 0) by
      filter_upwards [Iio_mem_nhds hU] with u hu
      exact TransportPrimitive.interiorCutoff_zero hab hu.le)).deriv

theorem interiorCutoff_deriv_zero_right {a b U} (hab : a < b)
    (hU : (a + 2 * b) / 3 < U) : deriv (TransportPrimitive.interiorCutoff a b) U = 0 := ((hasDerivAt_const U (1 : ℝ)).congr_of_eventuallyEq (show TransportPrimitive.interiorCutoff a b =ᶠ[𝓝 U] (fun _ => 1) by
      filter_upwards [Ioi_mem_nhds hU] with u hu
      exact TransportPrimitive.interiorCutoff_one hab hu.le)).deriv

end InteriorAliasClass

section CompleteWeightedUpdate

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

end CompleteWeightedUpdate

end NavierStokes.TemporalMeanUpdate
