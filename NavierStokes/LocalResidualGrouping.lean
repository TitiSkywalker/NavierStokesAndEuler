module

public import NavierStokes.AxisymmetricResidualGrouping
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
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
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
open Complex

@[expose] public section

/-!
# Actual harmonic residual grouping on a valid open chart

Closed wave supports need be disjoint only after intersection with the valid
chart. At a point in that chart, a nonzero left wave forces the right wave to
have a zero germ, so all cross-label transport terms vanish. The resulting
grouping retains the independent axisymmetric alias in the actual mean mode.
-/

noncomputable section

namespace NavierStokes.LocalResidualGrouping

open Set Function Filter MeasureTheory CorrectionState
open HarmonicResidual HarmonicFields HarmonicCalculus
open scoped Topology ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem transport_sum_self {ι} s R
    Vr Vθ Vz (u : ι → D → ComplexVector) {U} {x}
    (hu : ∀ l ∈ s, ∀ i, DifferentiableAt ℝ (u l · i) x)
    (hdisj : ∀ l ∈ s, ∀ j ∈ s, l ≠ j →
      Disjoint (U ∩ tsupport (u l)) (U ∩ tsupport (u j))) (hx : x ∈ U) :
    LinearWaveResidual.transport R Vr Vθ Vz (∑ l ∈ s, u l) (∑ l ∈ s, u l) x =
      ∑ l ∈ s, LinearWaveResidual.transport R Vr Vθ Vz (u l) (u l) x := by
  rw [Actual.transport_sum_left]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Actual.transport_sum_right s R Vr Vθ Vz (u l) u hu]
  apply Finset.sum_eq_single l
  · intro j hj hjl
    exact (fun R (Vr Vθ Vz : D → D)
      {U : Set D} {u v : D → ComplexVector}
      (hd : Disjoint (U ∩ tsupport u) (U ∩ tsupport v)) {x : D} (hx : x ∈ U) ↦ show LinearWaveResidual.transport R Vr Vθ Vz u v x = 0 by
        by_cases hu : u x = 0
        · ext i
          simp [LinearWaveResidual.transport, hu]
        · have he := (fun {U : Set D} {u v : D → ComplexVector}
            (hd : Disjoint (U ∩ tsupport u) (U ∩ tsupport v)) {x : D}
            (hx : x ∈ U) (hu : u x ≠ 0) ↦ show v =ᶠ[𝓝 x] fun _ => 0 by
            apply notMem_tsupport_iff_eventuallyEq.1
            intro hv
            exact disjoint_left.1 hd ⟨hx, (subset_closure hu : x ∈ tsupport u)⟩ ⟨hx, hv⟩) hd hx hu
          ext i
          fin_cases i <;> simp [LinearWaveResidual.transport, (he.eq_of_nhds : v x = 0), (fun i V ↦ show along V (v · i) x = 0 by
              have hei : (v · i) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
                he.mono (fun _ hy => congrFun hy i)
              simp [along, hei.fderiv_eq, fderiv_fun_const, Pi.zero_apply,
                _root_.zero_apply]), angularGenerator]) R Vr Vθ Vz
      (hdisj l hl j hj (Ne.symm hjl)) hx
  · exact fun h => (h hl).elim

/-- Only the nonlinear transport uses separation; all remaining terms use
the already proved linear finite-sum identity on the open chart. -/
theorem nonlinearResidual_sum {ι} s {U} (hU : IsOpen U)
    ε R {Vr Vθ Vz} Vt
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) B
    (u : ι → D → ComplexVector) (p : ι → D → ℂ)
    (hu : ∀ l ∈ s, ∀ i, ContDiffOn ℝ ∞ (u l · i) U)
    (hp : ∀ l ∈ s, ContDiffOn ℝ ∞ (p l) U)
    (hdisj : ∀ l ∈ s, ∀ j ∈ s, l ≠ j →
      Disjoint (U ∩ tsupport (u l)) (U ∩ tsupport (u j)))
    {x} (hx : x ∈ U) :
    Actual.nonlinearResidual ε R Vr Vθ Vz Vt B (∑ l ∈ s, u l) (∑ l ∈ s, p l) x =
      ∑ l ∈ s, Actual.nonlinearResidual ε R Vr Vθ Vz Vt B (u l) (p l) x := by
  unfold Actual.nonlinearResidual
  rw [Actual.linearResidual_sum s hU ε R Vt hr hθ hz B u p hu hp hx,
    transport_sum_self s R Vr Vθ Vz u (fun l hl i =>
      ((hu l hl i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) hdisj hx,
    Finset.sum_add_distrib]

/-- The coefficient formula is unchanged; the actual wave supports are
separated only inside the lifted valid domain. -/
theorem goodResidual_grouped {ι} labels (data : ι → LabelData D)
    {U} (hU : IsOpen U) {g} (hg : g.Regular U)
    B M p virtual
    (hB : ∀ i, ContDiffOn ℝ ∞ (B · i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M · i) U) (hp : ContDiffOn ℝ ∞ p U)
    (hd : ∀ l ∈ labels, (data l).Regular U)
    (hdisj : ∀ l ∈ labels, ∀ j ∈ labels, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (data l).wave)
        (liftDomain U ∩ tsupport (data j).wave))
    {x} (hx : x ∈ liftDomain U) i :
    goodResidual labels data g B M p virtual x i =
      (meanCoefficients g B M p i 0 x.1).re + virtual x.1 i +
      ∑ l ∈ labels, (field ((data l).residualCoefficients g B M i)
        (data l).frequency (data l).phase (data l).angularFrequency x).re := by
  have hlu := liftDomain_open hU
  have hf : MapsTo (Prod.fst : D × ℝ → D) (liftDomain U) U := fun _ hy => hy.1
  have hC (l) (hl : l ∈ labels) (j : Fin 3) :
      ContDiffOn ℝ ∞ ((data l).wave · j) (liftDomain U) :=
    field_smoothOn ((hd l hl).velocity j) (hd l hl).phase _ _
  have hA (l) (hl : l ∈ labels) :
      ContDiffOn ℝ ∞ (data l).pressureField (liftDomain U) :=
    field_smoothOn (hd l hl).pressure (hd l hl).phase _ _
  have hs := nonlinearResidual_sum (Vθ := angularDirection) labels hlu g.viscosity
    (g.radius ·.1) (liftDirection g.time) (liftDirection_smooth hg.radial)
    contDiffOn_const (liftDirection_smooth hg.axial) ((B ·.1) + (M ·.1))
    (fun l => (data l).wave) (fun l => (data l).pressureField) hC hA hdisj hx
  unfold goodResidual
  rw [(Actual.nonlinearResidual_mean_add (Vθ := angularDirection) hlu g.viscosity
      (g.radius ·.1) (liftDirection g.time) (liftDirection_smooth hg.radial)
      contDiffOn_const (liftDirection_smooth hg.axial) (B ·.1) (M ·.1)
      (∑ l ∈ labels, (data l).wave) (p ·.1) (∑ l ∈ labels, (data l).pressureField)
      (fun i ↦ ((hB i).comp contDiffOn_fst hf : ContDiffOn ℝ ∞ (fun y => B y.1 i) (liftDomain U))) (fun i ↦ ((hM i).comp contDiffOn_fst hf : ContDiffOn ℝ ∞ (fun y => M y.1 i) (liftDomain U))) (fun j ↦ show ContDiffOn ℝ ∞
      ((∑ l ∈ labels, (data l).wave) · j) (liftDomain U) by simpa [Finset.sum_apply] using ContDiffOn.sum (fun l hl => hC l hl j)) (hp.comp contDiffOn_fst hf : ContDiffOn ℝ ∞ (fun y => p y.1) (liftDomain U)) (show ContDiffOn ℝ ∞ (∑ l ∈ labels, (data l).pressureField) (liftDomain U) by
          convert! ContDiffOn.sum hA using 1
          ext y
          simp [Finset.sum_apply]) hx), hs, (meanCoefficients_field hU g hg.radial hg.axial B M p hB hM hp hx)]
  simp [Pi.add_apply, Finset.sum_apply, add_re, re_sum]
  rw [(Finset.sum_congr (s₁ := labels) (s₂ := labels) rfl (fun l hl =>
      LabelData.residualCoefficients_field hU g hg.radial hg.axial B M hB hM
        (data l) (hd l hl) hx i))]
  simp [Finset.sum_sub_distrib]
  ring

theorem goodResidual_angularMean {ι} labels (data : ι → LabelData D)
    {U} (hU : IsOpen U) {g} (hg : g.Regular U)
    B M p virtual
    (hB : ∀ i, ContDiffOn ℝ ∞ (B · i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M · i) U) (hp : ContDiffOn ℝ ∞ p U)
    (hd : ∀ l ∈ labels, (data l).Regular U)
    (hdisj : ∀ l ∈ labels, ∀ j ∈ labels, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (data l).wave)
        (liftDomain U ∩ tsupport (data j).wave))
    (hkp : ∀ l ∈ labels, (data l).angularFrequency ≠ 0)
    {x} (hx : x ∈ U) i :
    realAngularMean (fun θ => goodResidual labels data g B M p virtual (x, θ) i) =
      meanResidualValue labels data g B M p virtual x i := by
  let F : ι → ℝ → ℝ := fun l θ => (field ((data l).residualCoefficients g B M i)
    (data l).frequency (data l).phase (data l).angularFrequency (x, θ)).re
  have hF (l : ι) : Continuous (F l) :=
    continuous_re.comp (field_angular_continuous _ _ _ _ _)
  rw [(show (fun θ => goodResidual labels data g B M p virtual (x, θ) i) =
      fun θ => (meanCoefficients g B M p i 0 x).re + virtual x i +
        ∑ l ∈ labels, (field ((data l).residualCoefficients g B M i)
          (data l).frequency (data l).phase (data l).angularFrequency (x, θ)).re by
      funext θ
      exact goodResidual_grouped labels data hU hg B M p virtual hB hM hp hd hdisj
        ⟨hx, mem_univ θ⟩ i)]
  change realAngularMean (fun θ => (meanCoefficients g B M p i 0 x).re + virtual x i +
    ∑ l ∈ labels, F l θ) = _
  rw [realAngularMean_add (f := fun _ => (meanCoefficients g B M p i 0 x).re + virtual x i)
    (g := fun θ => ∑ l ∈ labels, F l θ) continuous_const
    (continuous_finsetSum labels (fun l _ => hF l)),
    realAngularMean_const, realAngularMean_sum labels F (fun l _ => hF l)]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  exact realAngularMean_field _ _ _ (hkp l hl) x

theorem goodWaveResidual_grouped {ι} labels (data : ι → LabelData D)
    {U} (hU : IsOpen U) {g} (hg : g.Regular U)
    B M p virtual
    (hB : ∀ i, ContDiffOn ℝ ∞ (B · i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M · i) U) (hp : ContDiffOn ℝ ∞ p U)
    (hd : ∀ l ∈ labels, (data l).Regular U)
    (hdisj : ∀ l ∈ labels, ∀ j ∈ labels, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (data l).wave)
        (liftDomain U ∩ tsupport (data j).wave))
    (hkp : ∀ l ∈ labels, (data l).angularFrequency ≠ 0)
    {x} (hx : x ∈ liftDomain U) i :
    goodWaveResidual labels data g B M p virtual x i =
      ∑ l ∈ labels, (field ((data l).waveResidualCoefficients g B M i)
        (data l).frequency (data l).phase (data l).angularFrequency x).re := by
  rw [goodWaveResidual, goodResidual_grouped labels data hU hg B M p virtual
    hB hM hp hd hdisj hx i, goodResidual_angularMean labels data hU hg B M p virtual
    hB hM hp hd hdisj hkp hx.1 i]
  simp only [meanResidualValue, LabelData.waveResidualCoefficients, field_nonconstant,
    sub_re, Finset.sum_sub_distrib]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem liftDomain_eq_preimage U :
    liftDomain U = (Prod.fst : D × ℝ → D) ⁻¹' U := by
  ext x
  simp [liftDomain]

/-- The regularity needed for actual extraction, with separation only inside
the valid lifted open domain. -/
structure ExtractionRegular {ι : Type*} (U : Set D) (c : Context D) (s : State D)
    (labels : ℕ → Finset ι) (blockFamily : ι → HarmonicBlock D)
    (gaussianCoeffs aliasCoeffs : ι → BlockCoefficients D) (n : ℕ) : Prop where
  frame : (contextFrame c n).Regular U
  base : ∀ i, ContDiffOn ℝ ∞ (contextBase c n · i) U
  mean : ∀ i, ContDiffOn ℝ ∞ (stateMean s n · i) U
  pressure : ContDiffOn ℝ ∞ (s.pressure n) U
  blocks : ∀ l ∈ labels n, (ofBlock (blockFamily l) (gaussianCoeffs l) (aliasCoeffs l) n).Regular U
  gaussian : ∀ l ∈ labels n, ∀ i, SmoothCoefficients U (gaussianCoeffs l n i)
  aliasError : ∀ l ∈ labels n, ∀ i, SmoothCoefficients U (aliasCoeffs l n i)
  disjoint : ∀ l ∈ labels n, ∀ j ∈ labels n, l ≠ j →
    Disjoint (liftDomain U ∩ tsupport ((blockFamily l).oscillation n))
      (liftDomain U ∩ tsupport ((blockFamily j).oscillation n))
  angular_nonzero : ∀ l ∈ labels n, (blockFamily l).angularFrequency n ≠ 0

theorem ExtractionRegular.dataDisjoint {ι} {U} {c}
    {s} {labels} {blocks}
    {gaussian aliasCoeffs : ι → BlockCoefficients D} {n}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n) :
    ∀ l ∈ labels n, ∀ j ∈ labels n, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (ofBlock (blocks l) (gaussian l) (aliasCoeffs l) n).wave)
        (liftDomain U ∩ tsupport (ofBlock (blocks j) (gaussian j) (aliasCoeffs j) n).wave) := by
  intro l hl j hj hlj
  simpa [ofBlock_tsupport_wave] using h.disjoint l hl j hj hlj

theorem ExtractionRegular.erase {ι} {U} {c} {s}
    {labels} {blocks}
    {gaussian aliasCoeffs : ι → BlockCoefficients D} {n}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n) axis :
    ExtractionRegular U c (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis)
      labels blocks gaussian aliasCoeffs n :=
  ⟨h.frame, h.base, h.mean, h.pressure, h.blocks, h.gaussian, h.aliasError,
    h.disjoint, h.angular_nonzero⟩

theorem represented_goodResidual_angular_continuous {ι} {U}
    (hU : IsOpen U) {c} {s} {labels}
    {blocks} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    (hrep : BlockRepresentation labels blocks gaussian aliasCoeffs s) {n}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x} (hx : x ∈ U) i :
    Continuous (fun θ => stateGoodResidual c s n (x, θ) i) := by
  let data := fun l => ofBlock (blocks l) (gaussian l) (aliasCoeffs l) n
  rw [(show (fun θ => stateGoodResidual c s n (x, θ) i) =
      fun θ => (meanCoefficients (contextFrame c n) (contextBase c n) (stateMean s n)
        (fun y => (s.pressure n y : ℂ)) i 0 x).re + contextVirtual c n x i +
        ∑ l ∈ labels n, (field ((data l).residualCoefficients (contextFrame c n)
          (contextBase c n) (stateMean s n) i)
          (data l).frequency (data l).phase (data l).angularFrequency (x, θ)).re by
      funext θ
      rw [hrep.goodResidual_eq c n (x, θ) i]
      exact goodResidual_grouped (labels n) data hU h.frame _ _ _ _ h.base h.mean
        (ofRealCLM.contDiff.comp_contDiffOn h.pressure)
        h.blocks h.dataDisjoint ⟨hx, mem_univ θ⟩ i)]
  exact continuous_const.add (continuous_finsetSum (labels n) (fun l _ =>
    continuous_re.comp (field_angular_continuous _ _ _ _ _)))

theorem stateGoodWaveResidual_grouped_of_blockRepresentation {ι} {U}
    (hU : IsOpen U) {c} {s} {labels}
    {blocks} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    (hrep : BlockRepresentation labels blocks gaussian aliasCoeffs s) {n}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x} (hx : x ∈ liftDomain U) i :
    stateGoodWaveResidual c s n x i = ∑ l ∈ labels n,
      (residualBlock c s (blocks l) (gaussian l) (aliasCoeffs l)).oscillation n x i := by
  rw [hrep.goodWaveResidual_eq c n x i]
  exact goodWaveResidual_grouped (labels n) _ hU h.frame _ _ _ _ h.base h.mean
    (ofRealCLM.contDiff.comp_contDiffOn h.pressure)
    h.blocks h.dataDisjoint h.angular_nonzero hx i

theorem stateMeanCoefficientValue_eq_average {ι} {U} (hU : IsOpen U)
    {c} {s} {labels}
    {blocks} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    (hrep : BlockRepresentation labels blocks gaussian aliasCoeffs s) {n}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x} (hx : x ∈ U) i :
    stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s n x i =
      angularAverage (fun m y => stateGoodResidual c s m y i) n x := by
  simp [angularAverage]
  simp_rw [hrep.goodResidual_eq c n]
  exact (goodResidual_angularMean (labels n) _ hU h.frame _ _ _ _ h.base h.mean
    (ofRealCLM.contDiff.comp_contDiffOn h.pressure)
    h.blocks h.dataDisjoint h.angular_nonzero hx i).symm

/-- Actual nonconstant grouping with local support separation and an
arbitrary independent axisymmetric alias. -/
theorem stateGoodWaveResidual_grouped {ι} {U} (hU : IsOpen U)
    {c} {s} {labels}
    {blocks} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    {axis}
    (hrep : AxisymmetricResidualGrouping.Representation labels blocks gaussian aliasCoeffs s axis)
    {n} (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x} (hx : x ∈ liftDomain U) i :
    stateGoodWaveResidual c s n x i = ∑ l ∈ labels n,
      (residualBlock c s (blocks l) (gaussian l) (aliasCoeffs l)).oscillation n x i := by
  have hr := h.erase axis
  have he := AxisymmetricResidualGrouping.stateGoodWaveResidual_addAxisymmetricAlias c
    (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis) axis n x i
    ((represented_goodResidual_angular_continuous hU hrep.erase hr hx.1 i).intervalIntegrable _ _)
  rw [AxisymmetricResidualGrouping.add_eraseAxisymmetricAlias] at he
  rw [he, stateGoodWaveResidual_grouped_of_blockRepresentation hU hrep.erase hr hx i]
  rfl

theorem stateGoodResidual_angularAverage {ι} {U} (hU : IsOpen U)
    {c} {s} {labels}
    {blocks} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    {axis}
    (hrep : AxisymmetricResidualGrouping.Representation labels blocks gaussian aliasCoeffs s axis)
    {n} (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x} (hx : x ∈ U) i :
    angularAverage (fun m y => stateGoodResidual c s m y i) n x =
      stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s n x i - axis n x i := by
  have hr := h.erase axis
  have he := AxisymmetricResidualGrouping.angularAverage_sub_axisymmetric
    (fun m y => stateGoodResidual c (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis)
      m y i) (fun m y => axis m y i) n x ((represented_goodResidual_angular_continuous hU hrep.erase hr hx i).intervalIntegrable _ _)
  rw [(show (fun m y => stateGoodResidual c
      (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis) m y i - axis m y.1 i) =
      (fun m y => stateGoodResidual c s m y i) by
      funext m y
      rw [AxisymmetricResidualGrouping.stateGoodResidual_eraseAxisymmetricAlias]
      exact add_sub_cancel_right _ _), ← stateMeanCoefficientValue_eq_average hU hrep.erase hr hx i,
    AxisymmetricResidualGrouping.stateMeanCoefficientValue_erase] at he
  exact he

theorem stateFullResidual_reconstructed {ι} {U} (hU : IsOpen U)
    {c} {s} {labels}
    {blocks} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    {axis}
    (hrep : AxisymmetricResidualGrouping.Representation labels blocks gaussian aliasCoeffs s axis)
    {n} (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x} (hx : x ∈ liftDomain U) i :
    stateFullResidual c s n x i =
      (∑ l ∈ labels n,
        (residualBlock c s (blocks l) (gaussian l) (aliasCoeffs l)).oscillation n x i) +
      (stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s n x.1 i - axis n x.1 i) +
      s.errors.total n x i := by
  have he := stateGoodWaveResidual_grouped hU hrep h hx i
  simp [stateGoodWaveResidual] at he
  rw [stateGoodResidual_angularAverage hU hrep h hx.1 i] at he
  simp [stateGoodResidual, Pi.sub_apply] at he
  linarith

end NavierStokes.LocalResidualGrouping
