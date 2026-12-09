module

public import NavierStokes.HarmonicWaveInteraction
public import NavierStokes.LocalizedWaveBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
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
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# Mean interactions from support-local phase estimates

The phase normal is estimated only on the genuine native phase patch.
Outside that patch the wave coefficients have zero germs, which force
the actual mean interaction to have a zero germ as well.
-/

noncomputable section

namespace NavierStokes.LocalizedMeanInteraction

open Set Function Filter WeightedClasses HarmonicCalculus HarmonicFields
open LocalizedWaveBounds WaveInteractionBounds HarmonicMeanInteraction
open scoped Topology ContDiff BigOperators ComplexConjugate


variable {D : Type} {I E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev LocalMean (s : StripData D) (C : ℕ → I → Set D) (α : ℝ)
    (f : ℕ → I → D → E) : Prop := LocalClass s C (fun _ _ x => s.zeta x) α f

noncomputable def LocalMeanVector (s : StripData D) (C : ℕ → I → Set D) (H : ℝ)
    (m : ℕ → I → D → ComplexVector) : Prop :=
  LocalMean s C (H + 1) (fun n l x => m n l x 0) ∧
    LocalMean s C H (fun n l x => m n l x 1) ∧
    LocalMean s C H (fun n l x => m n l x 2)

theorem localMean_component {s} {C} {H}
    {m : ℕ → I → D → ComplexVector} (hm : LocalMeanVector s C H m) i :
    LocalMean s C H (fun n l x => m n l x i) := by
  fin_cases i
  · exact hm.1.mono_exponent (by linarith)
  · exact hm.2.1
  · exact hm.2.2

theorem local_cmul {s} {C}
    {w v} {α β} {f g : ℕ → I → D → ℂ}
    (hf : LocalClass s C w α f) (hg : LocalClass s C v β g) :
    LocalClass s C (fun n l x => w n l x * v n l x) (α + β)
      (fun n l x => f n l x * g n l x) :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ ℂ)

theorem local_mean_wave_cmul {s} {C}
    {P} {α β} {f g : ℕ → I → D → ℂ}
    (hf : LocalMean s C α f) (hg : LocalWave s C P β g)
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) :
    LocalWave s C P (α + β) (fun n l x => f n l x * g n l x) := by
  apply (local_cmul hf hg).mono_weight hg.weight_nonneg
  intro n l x hx _
  exact mul_le_of_le_one_left (hg.weight_nonneg n l x hx) (hζ x hx)

theorem local_wave_mean_cmul {s} {C}
    {P} {α β} {f g : ℕ → I → D → ℂ}
    (hf : LocalWave s C P α f) (hg : LocalMean s C β g)
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) :
    LocalWave s C P (α + β) (fun n l x => f n l x * g n l x) := by
  simpa [add_comm β α, mul_comm] using local_mean_wave_cmul hg hf hζ

theorem local_along {s} {C}
    {w} {α β} {f : ℕ → I → D → E} {V}
    (hf : LocalClass s C w α f) (hV : LocalUnweighted s C β V) :
    LocalClass s C w (α + β) (fun n l => along (V n l) (f n l)) := by
  have hh := hV.bilinear hf.fderiv (ContinuousLinearMap.apply ℝ E)
  simp [one_mul, add_comm β α] at hh ⊢
  exact hh

theorem local_div_radius {s} {C}
    {w} {α κ} (G : Geometry s κ)
    {f : ℕ → I → D → ℂ} (hf : LocalClass s C w α f) :
    LocalClass s C w α (fun n l x => f n l x / (G.radius n x : ℂ)) := by
  simpa [zero_add, one_mul, mul_one, div_eq_mul_inv, mul_comm] using local_cmul (LocalClass.of_global (inverse_radius_complex G) : LocalUnweighted s C 0 (fun n _ x => ((G.radius n x : ℂ))⁻¹)) hf

theorem local_mean_advects_wave {s} {C}
    {P} {α H κ} (G : Geometry s κ) (hκ : κ ≤ 1)
    {m a : ℕ → I → D → ComplexVector} (hm : LocalMeanVector s C H m)
    (ha : ∀ i, LocalWave s C P α (fun n l x => a n l x i))
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) i :
    LocalWave s C P (α + H) (fun n l x =>
      strippedTransport G (m · l) (a · l) n x i) := by
  exact (((local_mean_wave_cmul hm.1
      (local_along (ha i) (LocalClass.of_global G.radial_class)) hζ).mono_exponent (show α + H ≤ H + 1 + (α + -κ) by linarith)).add (show LocalWave s C P (α + H) (fun n l x =>
      m n l x 1 / (G.radius n x : ℂ) * angularGenerator (a n l x) i) by simpa [add_comm H α] using (local_mean_wave_cmul (local_div_radius G hm.2.1)
          (angular_classes ha i) hζ))).add ((local_mean_wave_cmul hm.2.2
          (local_along (ha i) (LocalClass.of_global G.axial_class)) hζ).mono_exponent (show α + H ≤ H + (α + 1) by linarith))

theorem local_wave_advects_mean {s} {C}
    {P} {α H κ} (G : Geometry s κ) (hκ : 0 ≤ κ)
    {m a : ℕ → I → D → ComplexVector} (hm : LocalMeanVector s C H m)
    (ha : ∀ i, LocalWave s C P α (fun n l x => a n l x i))
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) i :
    LocalWave s C P (α + H - κ) (fun n l x =>
      strippedTransport G (a · l) (m · l) n x i) := by
  exact ((show LocalWave s C P (α + H - κ) (fun n l x =>
      a n l x 0 * along (G.radial n) (m n l · i) x) by simpa [sub_eq_add_neg, add_assoc] using (local_wave_mean_cmul (ha 0)
          (local_along (localMean_component hm i) (LocalClass.of_global G.radial_class)) hζ)).add ((local_wave_mean_cmul (local_div_radius G (ha 1))
          (angular_classes (localMean_component hm) i) hζ).mono_exponent (show α + H - κ ≤ α + H by linarith))).add ((local_wave_mean_cmul (ha 2)
          (local_along (localMean_component hm i) (LocalClass.of_global G.axial_class)) hζ).mono_exponent (show α + H - κ ≤ α + (H + 1) by linarith))

theorem local_normalDot {s} {C}
    {w} {α}
    {N : ℕ → I → D → EuclideanSpace ℝ (Fin 3)} {a : ℕ → I → D → ComplexVector}
    (hN : ∀ i, LocalUnweighted s C 0 (fun n l x => N n l x i))
    (ha : ∀ i, LocalClass s C w α (fun n l x => a n l x i)) :
    LocalClass s C w α (fun n l x => normalDot (N n l x) (a n l x)) := by
  have hh (i : Fin 3) : LocalClass s C w α
      (fun n l x => (N n l x i : ℂ) * a n l x i) := by
    simpa [zero_add] using real_mul_complex (hN i) (ha i)
  exact ((hh 0).add (hh 1)).add (hh 2)

theorem local_realCoefficient {s} {C}
    {P} {α} (a : ℕ → I → Coefficients D) j
    (ha : LocalWave s C P α (fun n l x => a n l j x))
    (han : LocalWave s C P α (fun n l x => a n l (-j) x)) :
    LocalWave s C P α (fun n l x => HarmonicResidual.realCoefficients (a n l) j x) := by
  apply (constant_complex_mul
      (ha.add (han.map (Complex.conjCLE : ℂ →L[ℝ] ℂ))) ((2 : ℂ)⁻¹)).congr
  intro n l x
  exact (HarmonicResidual.realCoefficients_apply (a n l) j x).symm

theorem local_frequency_mul_const {s} {C : ℕ → I → Set D}
    {β} {ν : ℕ → I → ℝ}
    (hν : LocalUnweighted s C β (fun n l _ => ν n l)) r :
    LocalUnweighted s C β (fun n l _ => ν n l * r) := by
  apply (constant_real_mul hν r).congr
  intro n l x
  ring

/-! ## Zero germs and globalization -/

omit [NormedSpace ℝ D] in
theorem realCoefficient_zero_germ {a : Coefficients D} {j} {x}
    (ha : a j =ᶠ[𝓝 x] fun _ => 0) (han : a (-j) =ᶠ[𝓝 x] fun _ => 0) :
    HarmonicResidual.realCoefficients a j =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [ha, han] with y hy hyn
  simp [HarmonicResidual.realCoefficients_apply, hy, hyn, map_zero, add_zero, mul_zero]

theorem crossCoefficients_zero_germ g
    k Φ kp m
    a j {x : D}
    (ha : ∀ i, a i j =ᶠ[𝓝 x] fun _ => 0) i :
    crossCoefficients g k Φ kp m a i j =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [eventually_all.2 ha, eventually_all.2 (fun r ↦ show along g.radial (a r j) =ᶠ[𝓝 x] fun _ => 0 by
      simpa [PeriodizedWaveBounds.along_zero] using
        ParticularWaveAssembly.along_germ (ha r) g.radial),
    eventually_all.2 (fun r ↦ show along g.axial (a r j) =ᶠ[𝓝 x] fun _ => 0 by
        simpa [PeriodizedWaveBounds.along_zero] using
          ParticularWaveAssembly.along_germ (ha r) g.axial)] with y hay hry hzy
  simp [crossCoefficients, coeff_add, transport_constant_left, transport_constant_right,
    derivativeCoefficient, hry, hzy, hay]
  fin_cases i <;> simp [angularGenerator]

theorem meanCross_zero_germ c
    h b
    n {j} {x : D}
    (hz : ∀ i, (b.velocity n i j =ᶠ[𝓝 x] fun _ => 0) ∧
      (b.velocity n i (-j) =ᶠ[𝓝 x] fun _ => 0)) i :
    meanCross c h b n i j =ᶠ[𝓝 x] fun _ => 0 :=
  crossCoefficients_zero_germ (HarmonicResidual.contextFrame c n)
    (b.frequency n) (b.phase n) (b.angularFrequency n) (tripleField h n)
    (blockAmplitude b n) j (fun r => realCoefficient_zero_germ (hz r).1 (hz r).2) i

theorem local_of_uniform {s} {C}
    {w} {α} {f : I → ℕ → D → E}
    (hf : LabelSumBounds.UniformClass s (fun l n => w n l) α f) :
    LocalClass s C w α (fun n l => f l n) := by
  refine ⟨fun n l x hx => hf.weight_nonneg l n x hx,
    fun n l x hx _ => (hf.smooth l n).contDiffAt (s.isOpen_domain.mem_nhds hx), ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  exact ⟨A, hA, p, fun n l x hx _ j hj => hb l n x hx j hj⟩

theorem uniform_of_supported_local {s} {C}
    {w} {α} {f : ℕ → I → D → E}
    (hf : LocalClass s C w α f)
    (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l → f n l =ᶠ[𝓝 x] fun _ => 0) :
    LabelSumBounds.UniformClass s (fun l n => w n l) α (fun l n => f n l) := by
  have hB : LocalClass s (fun _ _ => univ) w α f := hf.enlarge (by
    intro n l x hx _
    by_cases hi : x ∈ C n l
    · exact Or.inl hi
    · exact Or.inr (hz n l x hx hi))
  refine ⟨fun l n x hx => hB.weight_nonneg n l x hx,
    fun l n x hx => (hB.smooth n l x hx (mem_univ x)).contDiffWithinAt, ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hB.bounds m
  exact ⟨A, hA, p, fun l n x hx j hj => hb n l x hx (mem_univ x) j hj⟩

/-- All constants precede the external label as well as the band.
Only the actual phase patch carries a normal estimate. -/
theorem uniform_realMeanCross_class {s} {C}
    {P : ℕ → I → D → ℝ} {α H κ}
    c (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hκ : κ ≤ 1 / 2) hR
    {h} (hh : MeanIncrementBounds.IncrementBounds s H h)
    {b : I → CorrectionState.HarmonicBlock D}
    (hb : ∀ i j, j ≠ 0 → LabelSumBounds.UniformClass s
      (fun l n x => Real.sqrt (s.zeta x) * P n l x) α (fun l n x => (b l).velocity n i j x))
    (hN : ∀ i, LocalUnweighted s C 0 (fun n l x => slowNormal c ho hR (b l).phase n x i))
    (hk : LocalUnweighted s C (-(1 / 2)) (fun n l _ => (b l).frequency n))
    (hkp : LocalUnweighted s C (-(1 / 2)) (fun n l _ => ((b l).angularFrequency n : ℝ)))
    (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l →
      ∀ i j, j ≠ 0 → (b l).velocity n i j =ᶠ[𝓝 x] fun _ => 0)
    {j} (hj : j ≠ 0) i :
    LabelSumBounds.UniformClass s (fun l n x => Real.sqrt (s.zeta x) * P n l x)
      (α + H - 1 / 2) (fun l n x =>
        HarmonicResidual.realCoefficients (meanCross c h (b l) n i) j x) := by
  have hm : LocalMeanVector s C H (fun n (_ : I) => tripleField h n) :=
    ⟨LocalClass.of_global (tripleField_bound hh).1,
      LocalClass.of_global (tripleField_bound hh).2.1,
      LocalClass.of_global (tripleField_bound hh).2.2⟩
  have hc k (hk0 : k ≠ 0) := (fun {s : StripData D} {C : ℕ → I → Set D}
      {P : ℕ → I → D → ℝ} {α H κ : ℝ}
      c (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
      (hκ : κ ≤ 1 / 2) hR
      {h : I → MeanIncrementBounds.Triple D} {b : I → CorrectionState.HarmonicBlock D}
      (hm : LocalMeanVector s C H (fun n l => tripleField (h l) n))
      (hb : ∀ i j, j ≠ 0 → LocalWave s C P α (fun n l x => (b l).velocity n i j x))
      (hN : ∀ i, LocalUnweighted s C 0 (fun n l x => slowNormal c ho hR (b l).phase n x i))
      (hk : LocalUnweighted s C (-(1 / 2)) (fun n l _ => (b l).frequency n))
      (hkp : LocalUnweighted s C (-(1 / 2)) (fun n l _ => ((b l).angularFrequency n : ℝ)))
      {j : ℤ} (hj : j ≠ 0) i ↦ show LocalWave s C P (α + H - 1 / 2) (fun n l x => meanCross c (h l) (b l) n i j x) by
      have ha := (fun {s : StripData D} {C : ℕ → I → Set D}
          {P : ℕ → I → D → ℝ} {α : ℝ} {b : I → CorrectionState.HarmonicBlock D}
          (hb : ∀ i j, j ≠ 0 → LocalWave s C P α (fun n l x => (b l).velocity n i j x))
          {j : ℤ} hj i ↦ ((local_realCoefficient (fun n l => (b l).velocity n i) j (hb i j hj)
          (hb i (-j) (neg_ne_zero.2 hj))) : LocalWave s C P α (fun n l x => blockAmplitude (b l) n i j x))) hb hj
      have hν := local_frequency_mul_const hk (j : ℝ)
      apply (((fun {s : StripData D} {C : ℕ → I → Set D}
            {P : ℕ → I → D → ℝ} {α H κ : ℝ} (G : Geometry s κ)
            (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
            {Φ : ℕ → I → D → ℝ} {ν : ℕ → I → ℝ} {m a : ℕ → I → D → ComplexVector}
            (hm : LocalMeanVector s C H m)
            (ha : ∀ i, LocalWave s C P α (fun n l x => a n l x i))
            (hN : ∀ i, LocalUnweighted s C 0 (fun n l x =>
              phaseNormal (G.radius n) (G.radial n) (G.angular n) (G.axial n) (Φ n l) x i))
            (hν : LocalUnweighted s C (-(1 / 2)) (fun n l _ => ν n l))
            (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) i ↦ show LocalWave s C P (α + H - 1 / 2) (fun n l x =>
              waveMeanCoefficient G (Φ · l) (ν · l)
                (m · l) (a · l) n x i) by
            exact (((local_mean_advects_wave G (by linarith) hm ha hζ i).mono_exponent
                (show α + H - 1 / 2 ≤ α + H by linarith)).add ((local_wave_advects_mean G hκ0 hm ha hζ i).mono_exponent
                (show α + H - 1 / 2 ≤ α + H - κ by linarith))).add (show LocalWave s C P (α + H - 1 / 2) (fun n l x =>
                phaseFactor (ν n l) * normalDot
                  (phaseNormal (G.radius n) (G.radial n) (G.angular n) (G.axial n) (Φ n l) x)
                  (m n l x) * a n l x i) by
                convert! (local_mean_wave_cmul
                    (frequency_mul (local_normalDot hN (localMean_component hm)) hν) (ha i) hζ) using 1
                ring)) (slowGeometry c ho hR) ho.kappa_nonneg hκ
          hm ha hN hν ho.weight_le_one i).add (show LocalWave s C P (α + H - 1 / 2)
          (fun n l x => angularCarrierTerm c (b l) (h l) j n x i) by
              convert! (local_mean_wave_cmul
                  (frequency_mul (local_div_radius (slowGeometry c ho hR) hm.2.1)
                    (local_frequency_mul_const hkp (j : ℝ))) (ha i) ho.weight_le_one) using 1
              ring)).congr
      intro n l x
      exact (meanCross_eq c ho hR (h l) (b l) j n x i).symm) c ho hκ hR hm
    (fun i j hj => local_of_uniform (hb i j hj)) hN hk hkp hk0 i
  exact uniform_of_supported_local (local_realCoefficient (fun n l => meanCross c h (b l) n i) j
      (hc j hj) (hc (-j) (neg_ne_zero.2 hj))) (fun n l x hx hC =>
    (fun c
      h b
      n {j : ℤ} (hj : j ≠ 0) {x : D}
      (hz : ∀ i k, k ≠ 0 → b.velocity n i k =ᶠ[𝓝 x] fun _ => 0) i ↦ show HarmonicResidual.realCoefficients (meanCross c h b n i) j =ᶠ[𝓝 x] fun _ => 0 by
        apply realCoefficient_zero_germ
        · grind [meanCross_zero_germ, neg_ne_zero]
        · apply meanCross_zero_germ c h b n
          intro r
          exact ⟨hz r (-j) (neg_ne_zero.2 hj), hz r (-(-j)) (by simpa using hj)⟩) c h (b l) n hj (hz n l x hx hC) i)

/-! ## The literal residual and interaction blocks -/

end NavierStokes.LocalizedMeanInteraction
