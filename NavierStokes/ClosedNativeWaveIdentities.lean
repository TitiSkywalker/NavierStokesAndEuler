module

public import NavierStokes.LocalizedCurlRealization
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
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
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.CopyAngularInvariance
open Complex

@[expose] public section

/-!
# Actual wave identities at closed native-cell points

All derivatives below are ambient derivatives at the selected point.  No
openness of a quantitative control cell, nor a zero germ at its flat boundary,
is required.
-/

namespace NavierStokes.ClosedNativeWaveIdentities

noncomputable section

open Set Function Filter HarmonicCalculus LinearWaveBounds WeightedClasses
open scoped Topology ContDiff BigOperators


variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem along_germ {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    V {f g : D → E} {x} (h : f =ᶠ[𝓝 x] g) :
    along V f x = along V g x :=
  congrArg (fun L : D →L[ℝ] E => L (V x)) h.fderiv_eq

theorem contDiffAt_along {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V} {f : D → E} {x}
    (hV : ContDiffAt ℝ ∞ V x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (along V f) x :=
  (hf.fderiv_right (by simp)).clm_apply hV

theorem eventually_differentiableAt {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : D → E} {x} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := ((hf.of_le (by simp) : ContDiffAt ℝ 1 f x).eventually (by simp)).mono (fun _ hy => hy.differentiableAt (by norm_num))

theorem along_along_mode_at {V} κ
    {Φ} {a} {x : D}
    (hV : ContDiffAt ℝ ∞ V x) (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x) :
    along V (along V (mode κ Φ a)) x =
      (along V (along V a) x +
        2 * phaseFactor κ * ofReal (along V Φ x) * along V a x +
        (phaseFactor κ * ofReal (along V (along V Φ) x) -
          (κ : ℂ) ^ 2 * ofReal (along V Φ x) ^ 2) * a x) * carrier κ Φ x := by
  let b : D → ℂ := fun y =>
    along V a y + phaseFactor κ * ofReal (along V Φ y) * a y
  have hDa := contDiffAt_along hV ha
  have hDΦ := contDiffAt_along hV hΦ
  have hDc : ContDiffAt ℝ ∞ (fun y => ofReal (along V Φ y)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x hDΦ
  have hb : ContDiffAt ℝ ∞ b x := hDa.add ((contDiffAt_const.mul hDc).mul ha)
  have da := ha.differentiableAt (by simp)
  have dΦ := hΦ.differentiableAt (by simp)
  have dDc := hDc.differentiableAt (by simp)
  rw [along_germ V (show along V (mode κ Φ a) =ᶠ[𝓝 x] mode κ Φ b by
      filter_upwards [eventually_differentiableAt hΦ, eventually_differentiableAt ha] with y hpy hay
      exact along_mode V κ hpy hay), along_mode V κ dΦ (hb.differentiableAt (by simp))]
  rw [(show along V b x = along V (along V a) x +
      phaseFactor κ * ofReal (along V (along V Φ) x) * a x +
      phaseFactor κ * ofReal (along V Φ x) * along V a x by
      dsimp [b]
      rw [along_add V (hDa.differentiableAt (by simp)) ((differentiableAt_const _).fun_mul dDc |>.fun_mul da),
        along_mul V ((differentiableAt_const _).fun_mul dDc) da,
        along_const_mul V (phaseFactor κ) dDc, along_ofReal V (hDΦ.differentiableAt (by simp))]
      ring)]
  dsimp [b]
  have hs := phaseFactor_sq κ
  ring_nf at hs ⊢
  rw [hs]
  ring

theorem along_along_const_germ {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V} {f} {c : E} {x : D}
    (hf : along V f =ᶠ[𝓝 x] fun _ => c) : along V (along V f) x = 0 := by
  rw [along_germ V hf]
  simp [along]

attribute [local simp] phaseNormal

theorem cylindricalLaplacian_phase_at R Vr Vθ Vz
    {Φ} {p} {x : D} (hΦθ : along Vθ Φ =ᶠ[𝓝 x] fun _ => p) :
    cylindricalLaplacian R Vr Vθ Vz Φ x =
      along Vr (phaseNormal R Vr Vθ Vz Φ · 0) x +
        phaseNormal R Vr Vθ Vz Φ x 0 / R x +
        along Vz (phaseNormal R Vr Vθ Vz Φ · 2) x := by
  simp [cylindricalLaplacian, along_along_const_germ hΦθ, smul_eq_mul]
  ring

theorem cylindricalVectorLaplacian_angular_independent_at R Vr Vθ Vz
    {a} {x : D}
    (haθ : ∀ i, along Vθ (a · i) =ᶠ[𝓝 x] fun _ => 0) :
    cylindricalVectorLaplacian R Vr Vθ Vz a x = fun i =>
      along Vr (along Vr (a · i)) x + (R x)⁻¹ • along Vr (a · i) x +
        along Vz (along Vz (a · i)) x +
        ((R x) ^ 2)⁻¹ • angularGenerator (angularGenerator (a x)) i := by
  funext i
  unfold cylindricalVectorLaplacian
  rw [(fun {E : Type}
   [NormedAddCommGroup E] [NormedSpace ℝ E]
   {f : D → E} {x : D}
   (hf : along Vθ f =ᶠ[𝓝 x] fun _ => 0) ↦ show cylindricalLaplacian R Vr Vθ Vz f x =
   along Vr (along Vr f) x + (R x)⁻¹ • along Vr f x + along Vz (along Vz f) x by simp [cylindricalLaplacian, along_along_const_germ hf, smul_zero, add_zero]) (haθ i)]
  rw [(show (fun j => along Vθ (a · j) x) = 0 by
      funext j
      exact (haθ j).self_of_nhds)]
  simp [(show angularGenerator 0 = 0 by
      funext j
      fin_cases j <;> simp [angularGenerator]), Pi.zero_apply, mul_zero, zero_add]

section Curl

open CurlClassBounds hiding ComplexVector

theorem phaseNormal_contDiffAt {R} {Vr Vθ Vz} {Φ} {x : D}
    (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) : ContDiffAt ℝ ∞ (phaseNormal R Vr Vθ Vz Φ) x := by
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact contDiffAt_along hr hΦ
  · exact (contDiffAt_along hθ hΦ).div hR hRn
  · exact contDiffAt_along hz hΦ

theorem normalCoefficient_contDiffAt {N} {a : D → ComplexVector} {x}
    (hN : ContDiffAt ℝ ∞ N x) (ha : ContDiffAt ℝ ∞ a x) (hne : N x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => normalCoefficient (N y) (a y)) x := (((contDiff_norm_sq ℝ).contDiffAt.comp x hN).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).smul
    ((complexCrossLinear.contDiff.contDiffAt.comp x
      (complexify.contDiff.contDiffAt.comp x hN)).clm_apply ha)

theorem cylindricalCurl_contDiffAt {R} {Vr Vθ Vz} {B : D → ComplexVector}
    {x} (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hB : ContDiffAt ℝ ∞ B x) : ContDiffAt ℝ ∞ (cylindricalCurl R Vr Vθ Vz B) x := by
  have hb := contDiffAt_pi.1 hB
  have hDr i := contDiffAt_along hr (hb i)
  have hDθ i := contDiffAt_along hθ (hb i)
  have hDz i := contDiffAt_along hz (hb i)
  apply contDiffAt_pi.2
  intro i
  fin_cases i
  · exact ((hR.inv hRn).smul (hDθ 2)).sub (hDz 1)
  · exact (hDz 0).sub (hDr 2)
  · exact ((hDr 1).add ((hR.inv hRn).smul (hb 1))).sub ((hR.inv hRn).smul (hDθ 0))

theorem carrier_contDiffAt K {Φ} {x : D} (hΦ : ContDiffAt ℝ ∞ Φ x) :
    ContDiffAt ℝ ∞ (carrier K Φ) x :=
  (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp x hΦ)).cexp

theorem vectorMode_contDiffAt K {Φ} {a} {x : D}
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (vectorMode K Φ a) x := contDiffAt_pi.2 (fun i => (contDiffAt_pi.1 ha i).mul (carrier_contDiffAt K hΦ))

theorem curlRemainder_contDiffAt K {R} {Vr Vθ Vz}
    {B : D → ComplexVector} {x}
    (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hB : ContDiffAt ℝ ∞ B x) : ContDiffAt ℝ ∞ (curlRemainder K R Vr Vθ Vz B) x := by
  rw [(funext (curlRemainder_eq K R Vr Vθ Vz B) : curlRemainder K R Vr Vθ Vz B =
      fun y => inverseCarrier K • cylindricalCurl R Vr Vθ Vz B y)]
  exact (cylindricalCurl_contDiffAt hR hRn hr hθ hz hB).const_smul (inverseCarrier K)

/-- Curl realization itself uses the first coefficient derivatives and
tangency at the selected point, with no surrounding geometric identities. -/
theorem cylindricalCurl_vectorPotential_of_differentiable
    R Vr Vθ Vz {K} (hK : K ≠ 0)
    {Φ} {a : D → ComplexVector} {x}
    (hΦ : DifferentiableAt ℝ Φ x)
    (hB : ∀ i, DifferentiableAt ℝ (coefficient R Vr Vθ Vz Φ a · i) x)
    (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0)
    (ht : normalDot (phaseNormal R Vr Vθ Vz Φ x) (a x) = 0) :
    cylindricalCurl R Vr Vθ Vz (vectorPotential K R Vr Vθ Vz Φ a) x =
      vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a) x := by
  rw [vectorPotential, cylindricalCurl_vectorMode R Vr Vθ Vz K
    (B := fun y => inverseCarrier K • coefficient R Vr Vθ Vz Φ a y) hΦ
    (fun i => (hB i).const_smul (inverseCarrier K)),
    cylindricalCurl_const_smul R Vr Vθ Vz (inverseCarrier K) hB, normalCross_smul]
  change (fun i => ((inverseCarrier K • cylindricalCurl R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) x) i +
      phaseFactor K * (inverseCarrier K • normalCross (phaseNormal R Vr Vθ Vz Φ x)
        (normalCoefficient (phaseNormal R Vr Vθ Vz Φ x) (a x))) i) * carrier K Φ x) = _
  rw [(normalCross_normalCoefficient hn ht)]
  ext i
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, vectorMode, mode,
    realizedCoefficient, Pi.add_apply, curlRemainder_eq]
  calc
    _ = (inverseCarrier K * cylindricalCurl R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) x i -
        (phaseFactor K * inverseCarrier K) * a x i) * carrier K Φ x := by ring
    _ = _ := by rw [(show phaseFactor K * inverseCarrier K = -1 by rw [mul_comm, inverseCarrier_phaseFactor hK])]; ring

theorem cylindricalCurl_vectorPotential_at {K} (hK : K ≠ 0)
    {R} {Vr Vθ Vz} {Φ} {a} {x : D}
    (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x)
    (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0)
    (ht : normalDot (phaseNormal R Vr Vθ Vz Φ x) (a x) = 0) :
    cylindricalCurl R Vr Vθ Vz (vectorPotential K R Vr Vθ Vz Φ a) x =
      vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a) x := by
  have hB := normalCoefficient_contDiffAt (phaseNormal_contDiffAt hR hRn hr hθ hz hΦ) ha hn
  exact cylindricalCurl_vectorPotential_of_differentiable R Vr Vθ Vz hK
    (hΦ.differentiableAt (by simp)) (fun i => (contDiffAt_pi.1 hB i).differentiableAt (by simp)) hn ht

/-- The actual cylindrical frame identities at one ambient point. -/
structure GeometryAt (R : D → ℝ) (Vr Vθ Vz : D → D) (x : D) : Prop where
  radius_smooth : ContDiffAt ℝ ∞ R x
  radius_ne : R x ≠ 0
  radial_smooth : ContDiffAt ℝ ∞ Vr x
  angular_smooth : ContDiffAt ℝ ∞ Vθ x
  axial_smooth : ContDiffAt ℝ ∞ Vz x
  radial_radius : along Vr R x = 1
  angular_radius : along Vθ R x = 0
  axial_radius : along Vz R x = 0
  radial_angular : fderiv ℝ Vθ x (Vr x) = fderiv ℝ Vr x (Vθ x)
  radial_axial : fderiv ℝ Vz x (Vr x) = fderiv ℝ Vr x (Vz x)
  angular_axial : fderiv ℝ Vz x (Vθ x) = fderiv ℝ Vθ x (Vz x)

theorem divergence_curl_zero_at {R} {Vr Vθ Vz} {x}
    (G : GeometryAt R Vr Vθ Vz x) {B : D → ComplexVector} (hB : ContDiffAt ℝ ∞ B x) :
    cylindricalDivergence R Vr Vθ Vz (cylindricalCurl R Vr Vθ Vz B) x = 0 := by
  have hBi := contDiffAt_pi.1 hB
  have db i := (hBi i).differentiableAt (by simp)
  have dr i := (contDiffAt_along G.radial_smooth (hBi i)).differentiableAt (by simp)
  have dθ i := (contDiffAt_along G.angular_smooth (hBi i)).differentiableAt (by simp)
  have dz i := (contDiffAt_along G.axial_smooth (hBi i)).differentiableAt (by simp)
  have dinv := (G.radius_smooth.inv G.radius_ne).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun y => (R y)⁻¹) x at dinv
  have dR := G.radius_smooth.differentiableAt (by simp)
  have dVr := G.radial_smooth.differentiableAt (by simp)
  have dVθ := G.angular_smooth.differentiableAt (by simp)
  have dVz := G.axial_smooth.differentiableAt (by simp)
  simp only [cylindricalDivergence, cylindricalCurl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [along_sub Vr (dinv.fun_smul (dθ 2)) (dz 1),
    along_sub Vθ (dz 0) (dr 2),
    along_sub Vz ((dr 1).fun_add (dinv.fun_smul (db 1))) (dinv.fun_smul (dθ 0)),
    along_add Vz (dr 1) (dinv.fun_smul (db 1)), along_real_smul Vr dinv (dθ 2),
    along_real_smul Vz dinv (db 1), along_real_smul Vz dinv (dθ 0), (show along Vr (fun y => (R y)⁻¹) x = -((R x)⁻¹) ^ 2 by
        rw [along_inv Vr dR G.radius_ne, G.radial_radius]
        simp), (show along Vz (fun y => (R y)⁻¹) x = 0 by rw [along_inv Vz dR G.radius_ne, G.axial_radius, mul_zero]), (fun i ↦ along_commute (hBi i) dVr dVθ G.radial_angular) 2, (fun i ↦ along_commute (hBi i) dVr dVz G.radial_axial) 1, (fun i ↦ along_commute (hBi i) dVθ dVz G.angular_axial) 0]
  simp only [zero_smul, zero_add, real_smul, ofReal_neg, ofReal_pow]
  ring

theorem cylindricalDivergence_germ {R} {Vr Vθ Vz}
    {a b} {x : D} (h : a =ᶠ[𝓝 x] b) :
    cylindricalDivergence R Vr Vθ Vz a x = cylindricalDivergence R Vr Vθ Vz b x := by
  have hc i : (a · i) =ᶠ[𝓝 x] fun y => b y i := h.fun_comp (· i)
  unfold cylindricalDivergence
  rw [along_germ Vr (hc 0), along_germ Vθ (hc 1), along_germ Vz (hc 2), h.self_of_nhds]

theorem realizedCoefficient_divergence_at {K} (hK : K ≠ 0)
    {R} {Vr Vθ Vz} {Φ} {a} {x : D}
    (G : GeometryAt R Vr Vθ Vz x) (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x)
    (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0)
    (ht : (fun y => normalDot (phaseNormal R Vr Vθ Vz Φ y) (a y)) =ᶠ[𝓝 x] fun _ => 0) :
    cylindricalDivergence R Vr Vθ Vz
      (vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a)) x = 0 := by
  rw [← cylindricalDivergence_germ ((fun {K : ℝ} (hK : K ≠ 0)
      {R : D → ℝ} {Vr Vθ Vz : D → D} {Φ : D → ℝ} {a : D → ComplexVector} {x : D}
      (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
      (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
      (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x)
      (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0)
      (ht : (fun y => normalDot (phaseNormal R Vr Vθ Vz Φ y) (a y)) =ᶠ[𝓝 x] fun _ => 0) ↦ show cylindricalCurl R Vr Vθ Vz (vectorPotential K R Vr Vθ Vz Φ a) =ᶠ[𝓝 x]
        vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a) by
      have hN := phaseNormal_contDiffAt hR hRn hr hθ hz hΦ
      filter_upwards [eventually_differentiableAt hΦ, eventually_differentiableAt (normalCoefficient_contDiffAt hN ha hn),
        hN.continuousAt.eventually_ne hn, ht] with y hpy hby hny hty
      exact cylindricalCurl_vectorPotential_of_differentiable R Vr Vθ Vz hK hpy
        (differentiableAt_pi.1 hby ·) hny hty) hK G.radius_smooth G.radius_ne
    G.radial_smooth G.angular_smooth G.axial_smooth hΦ ha hn ht)]
  exact divergence_curl_zero_at G ((fun K {R : D → ℝ} {Vr Vθ Vz : D → D}
      {Φ : D → ℝ} {a : D → ComplexVector} {x : D}
      (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
      (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
      (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x)
      (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0) ↦ show ContDiffAt ℝ ∞ (vectorPotential K R Vr Vθ Vz Φ a) x by
      exact vectorMode_contDiffAt K hΦ ((normalCoefficient_contDiffAt (phaseNormal_contDiffAt hR hRn hr hθ hz hΦ) ha hn).const_smul (inverseCarrier K))) K G.radius_smooth G.radius_ne
    G.radial_smooth G.angular_smooth G.axial_smooth hΦ ha hn)

end Curl

/-! ## Literal cutoff/curl residual from primitive pointwise data -/

structure ExactAt (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) (x : D) : Prop where
  radial_profile : ContDiffAt ℝ ∞ d.radialProfile x
  phase : ContDiffAt ℝ ∞ (a.phase n) x
  amplitude : ∀ j, ContDiffAt ℝ ∞ (a.amplitude n · j) x
  radius : DifferentiableAt ℝ (a.radius n) x
  radial_base : DifferentiableAt ℝ (a.radialBase n) x
  frequency_base : DifferentiableAt ℝ (a.frequencyBase n) x
  axial_base : DifferentiableAt ℝ (a.axialBase n) x
  pressure : DifferentiableAt ℝ (a.pressure n) x
  radius_nonzero : a.radius n x ≠ 0
  radial_radius : along (d.radialField n) (a.radius n) x = 1
  base_angular : ∀ j, along (fun _ => d.angular) (LinearWaveResidual.base (a.radius n) (a.radialBase n) (a.frequencyBase n) (a.axialBase n) · j) x = 0
  amplitude_angular : ∀ j,
    along (fun _ => d.angular) (a.amplitude n · j) =ᶠ[𝓝 x] fun _ => 0
  phase_angular : ∃ p, along (fun _ => d.angular) (a.phase n) =ᶠ[𝓝 x] fun _ => p
  pressure_angular : along (fun _ => d.angular) (a.pressure n) x = 0

theorem harmonicResidual_eq_at {a} {s}
    {d} {n} {x : D} (h : ExactAt a s d n x) :
    a.harmonicResidual s d n x = fun j =>
      (a.principal s d n x j + a.remainder s d n x j) * carrier (a.frequency n) (a.phase n) x := by
  obtain ⟨pθ, hpθ⟩ := h.phase_angular
  have hr : ContDiffAt ℝ ∞ (d.radialField n) x := by apply (contDiffAt_const.add ((h.radial_profile.smul contDiffAt_const).const_smul (d.radialScale n)))
  exact (fun (ε κ : ℝ) (R b F G : D → ℝ)
      {Vr Vθ Vz : D → D} (Vf Vs : D → D) {Φ : D → ℝ} {a : D → ComplexVector}
      {p : D → ℂ} {pθ : ℝ} {x : D}
      (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
      (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ∀ i, ContDiffAt ℝ ∞ (a · i) x)
      (hR : DifferentiableAt ℝ R x) (hb : DifferentiableAt ℝ b x)
      (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
      (hRx : R x ≠ 0) (hDr : along Vr R x = 1)
      (hBθ : ∀ i, along Vθ (LinearWaveResidual.base R b F G · i) x = 0)
      (haθ : ∀ i, along Vθ (a · i) =ᶠ[𝓝 x] fun _ => 0)
      (hΦθ : along Vθ Φ =ᶠ[𝓝 x] fun _ => pθ)
      (hp : DifferentiableAt ℝ p x) (hpθ : along Vθ p x = 0) ↦ show LinearWaveResidual.linearResidual ε R Vr Vθ Vz (LinearWaveResidual.timeDirection ε Vf Vs)
        (LinearWaveResidual.complexBase R b F G) (vectorMode κ Φ a) (mode κ Φ p) x = fun i =>
        (LinearWaveResidual.principal ε κ R F G Vr Vθ Vz Vf Φ a p x i +
          LinearWaveResidual.remainder ε κ R b F G Vr Vθ Vz Vf Vs Φ a p x i) * carrier κ Φ x by
      have dΦ := hΦ.differentiableAt (by simp)
      have da i := (ha i).differentiableAt (by simp)
      ext i
      unfold LinearWaveResidual.linearResidual
      rw [show along (LinearWaveResidual.timeDirection ε Vf Vs) (vectorMode κ Φ a · i) x =
          (along (LinearWaveResidual.timeDirection ε Vf Vs) (a · i) x +
            phaseFactor κ * ofReal (along (LinearWaveResidual.timeDirection ε Vf Vs) Φ x) * a x i) *
              carrier κ Φ x from along_mode _ κ dΦ (da i)]
      rw [add_assoc _ (LinearWaveResidual.transport R Vr Vθ Vz (LinearWaveResidual.complexBase R b F G)
        (vectorMode κ Φ a) x i) (LinearWaveResidual.transport R Vr Vθ Vz (vectorMode κ Φ a)
          (LinearWaveResidual.complexBase R b F G) x i)]
      rw [(congrFun (LinearWaveResidual.linearAdvection_mode R b F G Vr Vθ Vz κ hR hb hF hG hRx hDr
          hBθ dΦ da (fun i => (haθ i).self_of_nhds)) i), (congrFun ((fun R {Vr Vθ Vz : D → D} κ
          {Φ : D → ℝ} {a : D → ComplexVector} {pθ : ℝ} {x : D}
          (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
          (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ∀ i, ContDiffAt ℝ ∞ (a · i) x)
          (haθ : ∀ i, along Vθ (a · i) =ᶠ[𝓝 x] fun _ => 0)
          (hΦθ : along Vθ Φ =ᶠ[𝓝 x] fun _ => pθ) ↦ show cylindricalVectorLaplacian R Vr Vθ Vz (vectorMode κ Φ a) x = fun i =>
            (LinearWaveResidual.viscousRemainder R Vr Vθ Vz κ Φ a x i -
              (κ : ℂ) ^ 2 * ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2) * a x i) *
              carrier κ Φ x by
          rw [(fun R {Vr Vθ Vz : D → D} κ
              {Φ : D → ℝ} {a : D → ComplexVector} {x : D}
              (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
              (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ∀ i, ContDiffAt ℝ ∞ (a · i) x) ↦ show cylindricalVectorLaplacian R Vr Vθ Vz (vectorMode κ Φ a) x = fun i =>
                (cylindricalVectorLaplacian R Vr Vθ Vz a x i +
                  2 * phaseFactor κ * phaseCross R Vr Vθ Vz Φ (a · i) x +
                  (phaseFactor κ * ofReal (cylindricalLaplacian R Vr Vθ Vz Φ x) -
                    (κ : ℂ) ^ 2 * ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2)) * a x i +
                  2 * phaseFactor κ * ofReal (phaseNormal R Vr Vθ Vz Φ x 1 / R x) *
                    angularGenerator (a x) i) * carrier κ Φ x by
              have hD (i : Fin 3) : along Vθ (fun y => a y i * carrier κ Φ y) x =
                  (along Vθ (a · i) x +
                    phaseFactor κ * ofReal (along Vθ Φ x) * a x i) * carrier κ Φ x :=
                along_mode Vθ κ (hΦ.differentiableAt (by simp)) ((fun i ↦ ((ha i).differentiableAt (by simp))) i)
              funext i
              change cylindricalLaplacian R Vr Vθ Vz (mode κ Φ (a · i)) x + _ = _
              rw [(fun i ↦ ((fun R {Vr Vθ Vz : D → D} κ
                  {Φ : D → ℝ} {a : D → ℂ} {x : D}
                  (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
                  (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x) ↦ show cylindricalLaplacian R Vr Vθ Vz (mode κ Φ a) x =
                    (cylindricalLaplacian R Vr Vθ Vz a x +
                      2 * phaseFactor κ * phaseCross R Vr Vθ Vz Φ a x +
                      (phaseFactor κ * ofReal (cylindricalLaplacian R Vr Vθ Vz Φ x) -
                        (κ : ℂ) ^ 2 * ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2)) * a x) *
                      carrier κ Φ x by
                  rw [← phaseSquare_eq_norm_sq]
                  unfold cylindricalLaplacian
                  rw [along_along_mode_at κ hr hΦ ha, along_along_mode_at κ hθ hΦ ha,
                    along_along_mode_at κ hz hΦ ha,
                    along_mode Vr κ (hΦ.differentiableAt (by simp)) (ha.differentiableAt (by simp))]
                  simp [phaseCross, phaseSquare, real_smul, smul_eq_mul,
                    ofReal_add, ofReal_mul, ofReal_pow]
                  ring) R κ hr hθ hz hΦ (ha i))) i]
              fin_cases i <;>
                simp [cylindricalVectorLaplacian, angularGenerator, vectorMode, hD 0, hD 1,
                  mode, real_smul, pow_two] <;> ring) R κ hr hθ hz hΦ ha,
            cylindricalVectorLaplacian_angular_independent_at R Vr Vθ Vz haθ,
            cylindricalLaplacian_phase_at R Vr Vθ Vz hΦθ]
          ext i
          simp [LinearWaveResidual.viscousRemainder, phaseCross, (haθ i).self_of_nhds]
          ring) R κ hr hθ hz hΦ ha haθ hΦθ) i), (congrFun (LinearWaveResidual.gradient_mode R Vr Vθ Vz κ dΦ hp hpθ) i)]
      simp [LinearWaveResidual.principal, LinearWaveResidual.remainder,
        LinearWaveResidual.slowTransport, LinearWaveResidual.materialPhaseDefect,
        LinearWaveResidual.along_timeDirection, ofReal_add, ofReal_mul, ofReal_pow]
      ring) (s.epsilon n) (a.frequency n)
    (a.radius n) (a.radialBase n) (a.frequencyBase n) (a.axialBase n)
    (d.fastField n) (fun _ => d.slow) hr contDiffAt_const contDiffAt_const
    h.phase h.amplitude h.radius h.radial_base h.frequency_base h.axial_base
    h.radius_nonzero h.radial_radius h.base_angular h.amplitude_angular hpθ h.pressure h.pressure_angular

theorem harmonicResidual_eq_good_add_excluded_at
    (a : WaveCoefficients D) s d
    ψ f source n x
    (h : ExactAt ((a.withCutoff ψ).addAmplitude f) s d n x)
    (ha : ∀ j, DifferentiableAt ℝ (a.amplitude n · j) x)
    (hψ : DifferentiableAt ℝ (ψ n) x)
    (hf : ∀ j, DifferentiableAt ℝ (f n · j) x)
    (hsolve : a.principal s d n x = -source n x) :
    ((a.withCutoff ψ).addAmplitude f).harmonicResidual s d n x +
        (source n x · * carrier (a.frequency n) (a.phase n) x) =
      (fun j => (a.goodCoefficient s d ψ f n x j +
        excludedSlotError d ψ a.amplitude source n x j) * carrier (a.frequency n) (a.phase n) x) := by
  rw [harmonicResidual_eq_at h]
  ext j
  have hej := congrFun (LocalizedWaveBounds.corrected_coefficient_eq_good_add_excluded_at
      a s d ψ f source n x ha hψ hf hsolve) j
  simp [Pi.add_apply] at hej ⊢
  change (_ + _) * carrier (a.frequency n) (a.phase n) x +
      source n x j * carrier (a.frequency n) (a.phase n) x = _
  rw [← add_mul, hej]

/-- These are symmetries of the uncorrected input fields. -/
structure AngularData (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (ψ : ℕ → D → ℝ) (n : ℕ) : Prop where
  radius : CopyAngularInvariance.Invariant d.angular (a.radius n)
  radial_base : CopyAngularInvariance.Invariant d.angular (a.radialBase n)
  frequency_base : CopyAngularInvariance.Invariant d.angular (a.frequencyBase n)
  axial_base : CopyAngularInvariance.Invariant d.angular (a.axialBase n)
  radial_field : CopyAngularInvariance.Invariant d.angular (d.radialField n)
  phase : ∃ p, CopyAngularInvariance.AffinePhase d.angular p (a.phase n)
  amplitude : CopyAngularInvariance.Invariant d.angular (a.amplitude n)
  pressure : CopyAngularInvariance.Invariant d.angular (a.pressure n)
  cutoff : CopyAngularInvariance.Invariant d.angular (ψ n)

/-- Only actual input jets and pointwise nondegeneracy enter this record. -/
structure RawJetsAt (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (ψ : ℕ → D → ℝ) (n : ℕ) (x : D) : Prop where
  radial_profile : ContDiffAt ℝ ∞ d.radialProfile x
  phase : ContDiffAt ℝ ∞ (a.phase n) x
  radius : ContDiffAt ℝ ∞ (a.radius n) x
  radial_base : DifferentiableAt ℝ (a.radialBase n) x
  frequency_base : DifferentiableAt ℝ (a.frequencyBase n) x
  axial_base : DifferentiableAt ℝ (a.axialBase n) x
  amplitude : ContDiffAt ℝ ∞ (a.amplitude n) x
  pressure : DifferentiableAt ℝ (a.pressure n) x
  cutoff : ContDiffAt ℝ ∞ (ψ n) x
  radius_ne : a.radius n x ≠ 0
  normal_ne : a.normal s d n x ≠ 0

namespace RawJetsAt

variable {a : WaveCoefficients D} {s : StripData D} {d : GraphDirections D}
  {ψ : ℕ → D → ℝ} {n : ℕ} {x : D} (h : RawJetsAt a s d ψ n x)

include h

theorem radial_field : ContDiffAt ℝ ∞ (d.radialField n) x :=
  contDiffAt_const.add ((h.radial_profile.smul contDiffAt_const).const_smul (d.radialScale n))

theorem curlCorrection : ContDiffAt ℝ ∞ ((a.withCutoff ψ).curlCorrection s d n) x :=
  curlRemainder_contDiffAt (a.frequency n) h.radius h.radius_ne h.radial_field
    contDiffAt_const contDiffAt_const (normalCoefficient_contDiffAt
      (phaseNormal_contDiffAt h.radius h.radius_ne h.radial_field contDiffAt_const contDiffAt_const h.phase)
      (h.cutoff.smul h.amplitude) h.normal_ne)

theorem corrected_amplitude : ContDiffAt ℝ ∞ ((a.corrected s d ψ).amplitude n) x :=
  (h.cutoff.smul h.amplitude).add h.curlCorrection

theorem corrected_exact (g : AngularData a s d ψ n)
    (hDr : along (d.radialField n) (a.radius n) x = 1) :
    ExactAt (a.corrected s d ψ) s d n x := by
  obtain ⟨pθ, hpθ⟩ := g.phase
  refine ⟨h.radial_profile, h.phase, contDiffAt_pi.1 h.corrected_amplitude,
    h.radius.differentiableAt (by simp), h.radial_base, h.frequency_base, h.axial_base,
    ?_, h.radius_ne, hDr, ?_, ?_, ?_, (g.cutoff.map₂ g.pressure (fun r p => (r : ℂ) * p) : CopyAngularInvariance.Invariant d.angular ((a.corrected s d ψ).pressure n)).along_zero x⟩
  · exact ((ofRealCLM.hasFDerivAt.comp x
      (h.cutoff.differentiableAt (by simp)).hasFDerivAt).differentiableAt).mul h.pressure
  · intro j
    exact ((CopyAngularInvariance.base_invariant g.radius g.radial_base
      g.frequency_base g.axial_base).component j).along_zero x
  · intro j
    exact Eventually.of_forall (fun y => ((CopyAngularInvariance.realizedCoefficient_invariant g.radius g.radial_field
        (CopyAngularInvariance.Invariant.const _) (CopyAngularInvariance.Invariant.const _) hpθ
        (g.cutoff.map₂ g.amplitude (fun r v => r • v)) (a.frequency n) : CopyAngularInvariance.Invariant d.angular ((a.corrected s d ψ).amplitude n)).component j).along_zero y)
  · exact ⟨pθ, (eventually_differentiableAt h.phase).mono (fun y hy => hpθ.directional_eq hy)⟩

theorem cancellation (g : AngularData a s d ψ n)
    (hDr : along (d.radialField n) (a.radius n) x = 1)
    source (hsolve : a.principal s d n x = -source n x) :
    (a.corrected s d ψ).harmonicResidual s d n x +
        (source n x · * carrier (a.frequency n) (a.phase n) x) =
      (fun j => (a.constructedGood s d ψ n x j + excludedSlotError d ψ a.amplitude source n x j) *
        carrier (a.frequency n) (a.phase n) x) := harmonicResidual_eq_good_add_excluded_at a s d ψ ((a.withCutoff ψ).curlCorrection s d)
    source n x (h.corrected_exact g hDr)
    (fun j => (contDiffAt_pi.1 h.amplitude j).differentiableAt (by simp))
    (h.cutoff.differentiableAt (by simp))
    (fun j => (contDiffAt_pi.1 h.curlCorrection j).differentiableAt (by simp)) hsolve

end RawJetsAt

section Copies

variable {I : Type} {a : PeriodizedWaveBounds.CopyData D I} {s : StripData D}
  {d : GraphDirections D} {C : ℕ → I → Set D} {P : ℕ → I → D → ℝ} {α κ : ℝ}

theorem native_realizes_curl_at n i x
    (h : RawJetsAt (a.raw i) s d (a.cutoff · i) n x)
    (hK : a.background.frequency n ≠ 0)
    (ht : normalDot (a.background.normal s d n x) (a.amplitude n i x) = 0) :
    CurlClassBounds.cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n) ((a.localized i).curlPotential s d n) x =
      vectorMode (a.background.frequency n) (a.background.phase n) ((a.corrected s d i).amplitude n) x := by
  apply cylindricalCurl_vectorPotential_at hK h.radius h.radius_ne h.radial_field
    contDiffAt_const contDiffAt_const h.phase (h.cutoff.smul h.amplitude) h.normal_ne
  change normalDot (a.background.normal s d n x) (a.cutoff n i x • a.amplitude n i x) = 0
  rw [LocalizedCurlRealization.normalDot_real_smul, ht, mul_zero]

theorem native_divergence_zero_at n i x
    (h : RawJetsAt (a.raw i) s d (a.cutoff · i) n x)
    (G : GeometryAt (a.background.radius n) (d.radialField n) (fun _ => d.angular) (d.axialField s n) x)
    (hK : a.background.frequency n ≠ 0)
    (ht : (fun y => normalDot (a.background.normal s d n y) (a.amplitude n i y)) =ᶠ[𝓝 x] fun _ => 0) :
    cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n)) x = 0 := by
  apply realizedCoefficient_divergence_at hK G h.phase (h.cutoff.smul h.amplitude) h.normal_ne
  filter_upwards [ht] with y hy
  change normalDot (a.background.normal s d n y) (a.cutoff n i y • a.amplitude n i y) = 0
  rw [LocalizedCurlRealization.normalDot_real_smul, hy, mul_zero]

end Copies

end

end NavierStokes.ClosedNativeWaveIdentities
