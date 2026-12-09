module

public import NavierStokes.HarmonicCalculus
public import NavierStokes.WeightedClasses
public import NavierStokes.OscillatoryCurl
public import NavierStokes.PhaseJetBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Classical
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import NavierStokes.Scaling
open ContinuousLinearMap

@[expose] public section

/-!
# Weighted classes of actual cylindrical curl corrections

All differential operators act on the actual coefficient functions. The
oscillatory carrier is removed only after applying the product rule. The
radial graph derivative and every cylindrical connection are retained.
-/

noncomputable section

namespace NavierStokes.CurlClassBounds

open Set Filter Function WeightedClasses
open scoped Topology ContDiff BigOperators InnerProductSpace


abbrev RealVector := ProblemStatement.Space
abbrev ComplexVector := HarmonicCalculus.ComplexVector

theorem nat_le_smooth (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

section Classes

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : StripData D} {w : ℕ → D → ℝ} {α β : ℝ}

theorem class_congr {f g : ℕ → D → E} (hf : MemClass s w α f)
    (hfg : ∀ n, EqOn (f n) (g n) s.domain) : MemClass s w α g := by
  refine ⟨hf.weight_nonneg, fun n => (hf.smooth n).congr (fun x hx => (hfg n hx).symm), ?_⟩
  intro m
  obtain ⟨C, hC, p, hB⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n x hx j hj
  have he := iteratedFDerivWithin_congr (𝕜 := ℝ) (hfg n) hx j
  rw [iteratedFDerivWithin_of_isOpen j s.isOpen_domain hx,
    iteratedFDerivWithin_of_isOpen j s.isOpen_domain hx] at he
  rw [← he]
  exact hB n x hx j hj

theorem class_neg {f : ℕ → D → E} (hf : MemClass s w α f) :
    MemClass s w α (fun n x => -f n x) := by
  simpa using hf.map (-ContinuousLinearMap.id ℝ E)

theorem class_sub {f g : ℕ → D → E} (hf : MemClass s w α f) (hg : MemClass s w α g) :
    MemClass s w α (fun n x => f n x - g n x) := by
  simpa [sub_eq_add_neg] using hf.add (class_neg hg)

theorem class_component {a : ℕ → D → ComplexVector} (ha : MemClass s w α a) i :
    MemClass s w α (fun n x => a n x i) := ha.map (proj i)

/-- The phase-jet domain corresponding to the actual strip data. -/
noncomputable def phaseDomain (s : StripData D) : PhaseJetBounds.Domain ℕ D where
  scale := s.slow
  carrier := fun _ => s.domain
  isOpen := fun _ => s.isOpen_domain
  one_le_scale := s.one_le_slow

theorem polynomialJets_unweighted {f : ℕ → D → E}
    (hf : PhaseJetBounds.PolynomialJets (phaseDomain s) f) : UnweightedClass s 0 f := by
  refine ⟨fun _ _ _ => zero_le_one, hf.smooth, ?_⟩
  intro m
  obtain ⟨C, hC, p, hB⟩ := hf.bound m
  refine ⟨C, zero_le_one.trans hC, p, ?_⟩
  intro n x hx j hj
  apply (hB n j hj x hx).trans
  simp [majorant, Real.rpow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) p)
    (zero_le_one.trans hC)

end Classes

/-- Real vectors embedded coordinatewise in the complex coefficient space. -/
noncomputable def complexify : RealVector →L[ℝ] ComplexVector :=
  ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i))

@[simp] theorem complexify_apply a i : complexify a i = (a i : ℂ) := rfl

noncomputable def complexCrossLinear : ComplexVector →L[ℝ] ComplexVector →L[ℝ] ComplexVector :=
  (proj 1).smulRight
      ((proj 2).smulRight (Pi.single 0 (1 : ℂ))) -
  (proj 2).smulRight
      ((proj 1).smulRight (Pi.single 0 (1 : ℂ))) +
  (proj 2).smulRight
      ((proj 0).smulRight (Pi.single 1 (1 : ℂ))) -
  (proj 0).smulRight
      ((proj 2).smulRight (Pi.single 1 (1 : ℂ))) +
  (proj 0).smulRight
      ((proj 1).smulRight (Pi.single 2 (1 : ℂ))) -
  (proj 1).smulRight
      ((proj 0).smulRight (Pi.single 2 (1 : ℂ)))

noncomputable def normalCross (n : RealVector) (a : ComplexVector) : ComplexVector :=
  complexCrossLinear (complexify n) a

attribute [local simp] complexCrossLinear

@[simp] theorem normalCross_zero n a :
    normalCross n a 0 = (n 1 : ℂ) * a 2 - (n 2 : ℂ) * a 1 := by
  simp [normalCross]

@[simp] theorem normalCross_one n a :
    normalCross n a 1 = (n 2 : ℂ) * a 0 - (n 0 : ℂ) * a 2 := by
  simp [normalCross]

@[simp] theorem normalCross_two n a :
    normalCross n a 2 = (n 0 : ℂ) * a 1 - (n 1 : ℂ) * a 0 := by
  simp [normalCross]

theorem normalCross_smul n a (c : ℂ) :
    normalCross n (c • a) = c • normalCross n a := by
  ext i
  fin_cases i <;> simp <;> ring

theorem normalCross_real_smul n a (c : ℝ) :
    normalCross n (c • a) = c • normalCross n a := by simp [normalCross]

/-- The actual coefficient in the vector potential (30). -/
noncomputable def normalCoefficient (n : RealVector) (a : ComplexVector) : ComplexVector :=
  (‖n‖ ^ 2)⁻¹ • normalCross n a

attribute [local simp] Complex.real_smul

theorem normalCross_normalCoefficient {n : RealVector} {a : ComplexVector}
    (hn : n ≠ 0) (ha : HarmonicCalculus.normalDot n a = 0) :
    normalCross n (normalCoefficient n a) = -a := by
  rw [normalCoefficient, normalCross_real_smul, (fun n a ↦ show normalCross n (normalCross n a) =
        HarmonicCalculus.normalDot n a • complexify n - (‖n‖ ^ 2) • a by
      rw [(show ‖n‖ ^ 2 = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 by rw [← real_inner_self_eq_norm_sq, OscillatoryCurl.inner_coordinates])]
      ext i
      fin_cases i <;>
        simp [HarmonicCalculus.normalDot, Complex.ofReal_add,
          Complex.ofReal_mul] <;> ring), ha, zero_smul,
    zero_sub, smul_neg, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hn)), one_smul]

section Coefficients

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}

end Coefficients

/-- Actual cylindrical curl, including the frame connection in its axial component. -/
noncomputable def cylindricalCurl {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (R : D → ℝ) (Vr Vθ Vz : D → D) (a : D → ComplexVector) (x : D) : ComplexVector :=
  ![(R x)⁻¹ • HarmonicCalculus.along Vθ (a · 2) x -
      HarmonicCalculus.along Vz (a · 1) x,
    HarmonicCalculus.along Vz (a · 0) x -
      HarmonicCalculus.along Vr (a · 2) x,
    HarmonicCalculus.along Vr (a · 1) x + (R x)⁻¹ • a x 1 -
      (R x)⁻¹ • HarmonicCalculus.along Vθ (a · 0) x]

section CurlClass

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {w : ℕ → D → ℝ} {α κ : ℝ}
  {R : D → ℝ} {Vr Vθ Vz : ℕ → D → D} {a : ℕ → D → ComplexVector}

end CurlClass

/-- The inverse frequency is the only band factor in the stripped curl error. -/
noncomputable def curlRemainder {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : ℝ) (R : D → ℝ) (Vr Vθ Vz : D → D) (B : D → ComplexVector) (x : D) : ComplexVector :=
  (1 / K) • (Complex.I • cylindricalCurl R Vr Vθ Vz B x)

section RemainderClasses

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {w : ℕ → D → ℝ} {α κ : ℝ}
  {R : D → ℝ} {Vr Vθ Vz : ℕ → D → D} {K : ℕ → ℝ}

noncomputable def carrierFrequency (s : StripData D) (n : ℕ) : ℝ :=
  Scaling.carrierFrequency (s.epsilon n)

theorem carrierFrequency_pos (s : StripData D) n : 0 < carrierFrequency s n :=
  Scaling.carrier_frequency_pos (s.epsilon_pos n)

/-- The rounded frequency itself supplies the half-power gain, uniformly in
any nonzero integer harmonic. -/
theorem harmonic_inverse_bandBound (s : StripData D) (j : ℕ → ℤ) (hj : ∀ n, j n ≠ 0) :
    BandBound s (1 / 2) (fun n => 1 / (carrierFrequency s n * (j n : ℝ))) := by
  refine ⟨1, zero_le_one, 0, ?_⟩
  intro n
  have hk := carrierFrequency_pos s n
  simp only [Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_of_pos hk, pow_zero, mul_one, one_mul]
  calc
    1 / (carrierFrequency s n * |(j n : ℝ)|) ≤ 1 / carrierFrequency s n :=
      div_le_div_of_nonneg_left zero_le_one hk (le_mul_of_one_le_right hk.le (show (1 : ℝ) ≤ |(j n : ℝ)| by exact_mod_cast Int.one_le_abs (hj n)) : carrierFrequency s n ≤ carrierFrequency s n * |(j n : ℝ)|)
    _ ≤ Real.sqrt (s.epsilon n) :=
      (Scaling.reciprocal_frequency_bounds (s.epsilon_pos n) (s.epsilon_le_one n)).2
    _ = _ := Real.sqrt_eq_rpow _

end RemainderClasses

section CurlIdentities

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem cylindricalCurl_contDiffOn {U} (hU : IsOpen U) {R}
    {Vr Vθ Vz} {B : D → ComplexVector}
    (hR : ContDiffOn ℝ ∞ (fun x => (R x)⁻¹) U)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    (hB : ContDiffOn ℝ ∞ B U) : ContDiffOn ℝ ∞ (cylindricalCurl R Vr Vθ Vz B) U := by
  have hb := contDiffOn_pi.1 hB
  have hDr i := HarmonicCalculus.contDiffOn_along hU hr (hb i)
  have hDθ i := HarmonicCalculus.contDiffOn_along hU hθ (hb i)
  have hDz i := HarmonicCalculus.contDiffOn_along hU hz (hb i)
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact (hR.smul (hDθ 2)).sub (hDz 1)
  · exact (hDz 0).sub (hDr 2)
  · exact ((hDr 1).add (hR.smul (hb 1))).sub (hR.smul (hDθ 0))

/-- Every coefficient derivative and cylindrical connection survives stripping. -/
theorem cylindricalCurl_vectorMode R Vr Vθ Vz K
    {Φ} {B : D → ComplexVector} {x}
    (hΦ : DifferentiableAt ℝ Φ x) (hB : ∀ i, DifferentiableAt ℝ (B · i) x) :
    cylindricalCurl R Vr Vθ Vz (HarmonicCalculus.vectorMode K Φ B) x =
      fun i => (cylindricalCurl R Vr Vθ Vz B x i + HarmonicCalculus.phaseFactor K *
        normalCross (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x) (B x) i) *
          HarmonicCalculus.carrier K Φ x := by
  have hD (V : D → D) (i : Fin 3) :
      HarmonicCalculus.along V (fun y => B y i * HarmonicCalculus.carrier K Φ y) x =
        (HarmonicCalculus.along V (B · i) x +
          HarmonicCalculus.phaseFactor K * Complex.ofReal (HarmonicCalculus.along V Φ x) * B x i) *
            HarmonicCalculus.carrier K Φ x :=
    HarmonicCalculus.along_mode V K hΦ (hB i)
  ext i
  fin_cases i <;>
    simp [cylindricalCurl, HarmonicCalculus.vectorMode, HarmonicCalculus.mode, hD,
      HarmonicCalculus.phaseNormal] <;> ring

theorem cylindricalCurl_const_smul R Vr Vθ Vz (c : ℂ)
    {B} {x : D} (hB : ∀ i, DifferentiableAt ℝ (B · i) x) :
    cylindricalCurl R Vr Vθ Vz (c • B ·) x = c • cylindricalCurl R Vr Vθ Vz B x := by
  ext i
  fin_cases i <;>
    simp [cylindricalCurl, Pi.smul_apply, smul_eq_mul,
      HarmonicCalculus.along_const_mul _ c (hB 0),
      HarmonicCalculus.along_const_mul _ c (hB 1),
      HarmonicCalculus.along_const_mul _ c (hB 2)] <;> ring

end CurlIdentities

section Divergence

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Primitive geometric identities for genuine cylindrical graph directions.
The bracket hypotheses concern derivatives of the direction fields themselves. -/
structure CylindricalGeometry (U : Set D) (R : D → ℝ) (Vr Vθ Vz : D → D) : Prop where
  isOpen : IsOpen U
  radius_smooth : ContDiffOn ℝ ∞ R U
  radius_ne : ∀ x ∈ U, R x ≠ 0
  radial_smooth : ContDiffOn ℝ ∞ Vr U
  angular_smooth : ContDiffOn ℝ ∞ Vθ U
  axial_smooth : ContDiffOn ℝ ∞ Vz U
  radial_radius : ∀ x ∈ U, HarmonicCalculus.along Vr R x = 1
  angular_radius : ∀ x ∈ U, HarmonicCalculus.along Vθ R x = 0
  axial_radius : ∀ x ∈ U, HarmonicCalculus.along Vz R x = 0
  radial_angular : ∀ x ∈ U, fderiv ℝ Vθ x (Vr x) = fderiv ℝ Vr x (Vθ x)
  radial_axial : ∀ x ∈ U, fderiv ℝ Vz x (Vr x) = fderiv ℝ Vr x (Vz x)
  angular_axial : ∀ x ∈ U, fderiv ℝ Vz x (Vθ x) = fderiv ℝ Vθ x (Vz x)

theorem along_commute {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : D → F} {V W} {x} (hf : ContDiffAt ℝ ∞ f x)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hbracket : fderiv ℝ W x (V x) = fderiv ℝ V x (W x)) :
    HarmonicCalculus.along V (HarmonicCalculus.along W f) x =
      HarmonicCalculus.along W (HarmonicCalculus.along V f) x := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (nat_le_smooth 2)
  have hDF := (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold HarmonicCalculus.along
  rw [fderiv_clm_apply hDF hW, fderiv_clm_apply hDF hV]
  simp [_root_.add_apply, ContinuousLinearMap.comp_apply,
    flip_apply]
  rw [hbracket, (hf2.isSymmSndFDerivAt (by norm_num)).eq (V x) (W x)]

theorem along_sub {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    V {f g : D → F} {x}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HarmonicCalculus.along V (fun y => f y - g y) x =
      HarmonicCalculus.along V f x - HarmonicCalculus.along V g x := by
  simp [HarmonicCalculus.along, fderiv_fun_sub hf hg, _root_.sub_apply]

theorem along_real_smul V {r : D → ℝ} {f : D → ℂ} {x}
    (hr : DifferentiableAt ℝ r x) (hf : DifferentiableAt ℝ f x) :
    HarmonicCalculus.along V (fun y => r y • f y) x =
      HarmonicCalculus.along V r x • f x + r x • HarmonicCalculus.along V f x := by
  simp only [HarmonicCalculus.along, fderiv_fun_smul hr hf, _root_.add_apply,
    _root_.smul_apply]
  exact add_comm _ _

theorem along_inv V {R : D → ℝ} {x}
    (hR : DifferentiableAt ℝ R x) (hne : R x ≠ 0) :
    HarmonicCalculus.along V (fun y => (R y)⁻¹) x =
      (-(R x ^ 2)⁻¹) * HarmonicCalculus.along V R x := by
  have h := (hasDerivAt_inv hne).comp_hasFDerivAt x hR.hasFDerivAt
  dsimp [comp_def] at h
  unfold HarmonicCalculus.along
  rw [h.fderiv]
  rfl

/-- Divergence of the actual cylindrical curl is zero, including its frame term. -/
theorem divergence_curl_zero {U} {R} {Vr Vθ Vz}
    (G : CylindricalGeometry U R Vr Vθ Vz) {B}
    (hB : ContDiffOn ℝ ∞ B U) {x : D} (hx : x ∈ U) :
    HarmonicCalculus.cylindricalDivergence R Vr Vθ Vz (cylindricalCurl R Vr Vθ Vz B) x = 0 := by
  have hBi := contDiffOn_pi.1 hB
  have db i := ((hBi i).contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dr i := (((fun i ↦ HarmonicCalculus.contDiffOn_along G.isOpen G.radial_smooth (hBi i)) i).contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dθ i := (((fun i ↦ HarmonicCalculus.contDiffOn_along G.isOpen G.angular_smooth (hBi i)) i).contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dz i := (((fun i ↦ HarmonicCalculus.contDiffOn_along G.isOpen G.axial_smooth (hBi i)) i).contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dinv := ((G.radius_smooth.inv G.radius_ne).contDiffAt
    (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun y => (R y)⁻¹) x at dinv
  have dR := (G.radius_smooth.contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dVr := (G.radial_smooth.contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dVθ := (G.angular_smooth.contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dVz := (G.axial_smooth.contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  simp only [HarmonicCalculus.cylindricalDivergence, cylindricalCurl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [along_sub Vr (dinv.fun_smul (dθ 2)) (dz 1),
    along_sub Vθ (dz 0) (dr 2),
    along_sub Vz ((dr 1).fun_add (dinv.fun_smul (db 1))) (dinv.fun_smul (dθ 0)),
    HarmonicCalculus.along_add Vz (dr 1) (dinv.fun_smul (db 1)),
    along_real_smul Vr dinv (dθ 2), along_real_smul Vz dinv (db 1),
    along_real_smul Vz dinv (dθ 0), (show HarmonicCalculus.along Vr (fun y => (R y)⁻¹) x = -((R x)⁻¹) ^ 2 by
        rw [along_inv Vr dR (G.radius_ne x hx), G.radial_radius x hx]
        simp), (show HarmonicCalculus.along Vz (fun y => (R y)⁻¹) x = 0 by rw [along_inv Vz dR (G.radius_ne x hx), G.axial_radius x hx, mul_zero]), (fun i ↦ along_commute ((hBi i).contDiffAt (G.isOpen.mem_nhds hx))
        dVr dVθ (G.radial_angular x hx)) 2, (fun i ↦ along_commute ((hBi i).contDiffAt (G.isOpen.mem_nhds hx))
        dVr dVz (G.radial_axial x hx)) 1, (fun i ↦ along_commute ((hBi i).contDiffAt (G.isOpen.mem_nhds hx))
        dVθ dVz (G.angular_axial x hx)) 0]
  simp only [zero_smul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
  ring

end Divergence

section ExplicitGraph

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

end ExplicitGraph

section Realization

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem phaseNormal_contDiffOn {U} {R} {Vr Vθ Vz}
    (G : CylindricalGeometry U R Vr Vθ Vz) {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ) U := by
  apply (contDiffOn_piLp 2).2
  intro i
  fin_cases i
  · exact HarmonicCalculus.contDiffOn_along G.isOpen G.radial_smooth hΦ
  · exact (HarmonicCalculus.contDiffOn_along G.isOpen G.angular_smooth hΦ).div
      G.radius_smooth G.radius_ne
  · exact HarmonicCalculus.contDiffOn_along G.isOpen G.axial_smooth hΦ

theorem normalCoefficient_contDiffOn {U} {N} {a : D → ComplexVector}
    (hN : ContDiffOn ℝ ∞ N U) (ha : ContDiffOn ℝ ∞ a U) (hne : ∀ x ∈ U, N x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => normalCoefficient (N x) (a x)) U := (((contDiff_norm_sq ℝ).comp_contDiffOn hN).inv (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 (hne x hx)))).smul
    (((hN.continuousLinearMap_comp complexify).continuousLinearMap_comp complexCrossLinear).clm_apply ha)

noncomputable def coefficient (R : D → ℝ) (Vr Vθ Vz : D → D)
    (Φ : D → ℝ) (a : D → ComplexVector) (x : D) : ComplexVector :=
  normalCoefficient (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x) (a x)

noncomputable def inverseCarrier (K : ℝ) : ℂ := Complex.I / (K : ℂ)

theorem inverseCarrier_phaseFactor {K} (hK : K ≠ 0) :
    inverseCarrier K * HarmonicCalculus.phaseFactor K = -1 := by
  have hk : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK
  unfold inverseCarrier HarmonicCalculus.phaseFactor
  calc
    Complex.I / (K : ℂ) * ((K : ℂ) * Complex.I) = Complex.I * Complex.I := by
      field_simp
    _ = -1 := Complex.I_mul_I

theorem curlRemainder_eq K R Vr Vθ Vz
    B (x : D) :
    curlRemainder K R Vr Vθ Vz B x = inverseCarrier K • cylindricalCurl R Vr Vθ Vz B x := by
  ext i
  simp [curlRemainder, inverseCarrier, div_eq_mul_inv,
    mul_left_comm, mul_assoc]

noncomputable def vectorPotential (K : ℝ) (R : D → ℝ) (Vr Vθ Vz : D → D)
    (Φ : D → ℝ) (a : D → ComplexVector) : D → ComplexVector :=
  HarmonicCalculus.vectorMode K Φ (inverseCarrier K • coefficient R Vr Vθ Vz Φ a ·)

noncomputable def realizedCoefficient (K : ℝ) (R : D → ℝ) (Vr Vθ Vz : D → D)
    (Φ : D → ℝ) (a : D → ComplexVector) (x : D) : ComplexVector :=
  a x + curlRemainder K R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) x

theorem vectorPotential_contDiffOn {U} {R} {Vr Vθ Vz}
    (G : CylindricalGeometry U R Vr Vθ Vz) K {Φ} {a : D → ComplexVector}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (ha : ContDiffOn ℝ ∞ a U)
    (hn : ∀ x ∈ U, HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x ≠ 0) :
    ContDiffOn ℝ ∞ (vectorPotential K R Vr Vθ Vz Φ a) U := by
  apply contDiffOn_pi.2
  intro i
  exact HarmonicCalculus.contDiffOn_mode K hΦ
    ((contDiffOn_pi.1 (normalCoefficient_contDiffOn (phaseNormal_contDiffOn G hΦ) ha hn) i).const_smul (inverseCarrier K))

/-- Formula (30): the actual curl of the vector potential equals the tangent
harmonic plus exactly the displayed coefficient-derivative remainder. -/
theorem cylindricalCurl_vectorPotential {U} {R} {Vr Vθ Vz}
    (G : CylindricalGeometry U R Vr Vθ Vz) {K} (hK : K ≠ 0)
    {Φ} {a : D → ComplexVector} (hΦ : ContDiffOn ℝ ∞ Φ U) (ha : ContDiffOn ℝ ∞ a U)
    (hn : ∀ x ∈ U, HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x ≠ 0)
    (ht : ∀ x ∈ U, HarmonicCalculus.normalDot (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x) (a x) = 0)
    {x} (hx : x ∈ U) :
    cylindricalCurl R Vr Vθ Vz (vectorPotential K R Vr Vθ Vz Φ a) x =
      HarmonicCalculus.vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a) x := by
  have hB : ContDiffOn ℝ ∞ (coefficient R Vr Vθ Vz Φ a) U :=
    normalCoefficient_contDiffOn (phaseNormal_contDiffOn G hΦ) ha hn
  have db i := ((contDiffOn_pi.1 hB i).contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [vectorPotential, cylindricalCurl_vectorMode R Vr Vθ Vz K
    (B := fun y => inverseCarrier K • coefficient R Vr Vθ Vz Φ a y) ((hΦ.contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt (by simp))
    (fun i => (db i).const_smul (inverseCarrier K)),
    cylindricalCurl_const_smul R Vr Vθ Vz (inverseCarrier K) db,
    normalCross_smul]
  change (fun i => ((inverseCarrier K • cylindricalCurl R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) x) i +
      HarmonicCalculus.phaseFactor K * (inverseCarrier K •
        normalCross (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x)
          (normalCoefficient (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x) (a x))) i) *
        HarmonicCalculus.carrier K Φ x) = _
  rw [(normalCross_normalCoefficient (hn x hx) (ht x hx))]
  ext i
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, HarmonicCalculus.vectorMode,
    HarmonicCalculus.mode, realizedCoefficient, Pi.add_apply, curlRemainder_eq]
  calc
    _ = (inverseCarrier K * cylindricalCurl R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) x i -
        (HarmonicCalculus.phaseFactor K * inverseCarrier K) * a x i) *
          HarmonicCalculus.carrier K Φ x := by ring
    _ = _ := by rw [(show HarmonicCalculus.phaseFactor K * inverseCarrier K = -1 by rw [mul_comm, inverseCarrier_phaseFactor hK])]; ring

theorem realizedCoefficient_divergence {U} {R} {Vr Vθ Vz}
    (G : CylindricalGeometry U R Vr Vθ Vz) {K} (hK : K ≠ 0)
    {Φ} {a : D → ComplexVector} (hΦ : ContDiffOn ℝ ∞ Φ U) (ha : ContDiffOn ℝ ∞ a U)
    (hn : ∀ x ∈ U, HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x ≠ 0)
    (ht : ∀ x ∈ U, HarmonicCalculus.normalDot (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ x) (a x) = 0)
    {x} (hx : x ∈ U) :
    HarmonicCalculus.cylindricalDivergence R Vr Vθ Vz
      (HarmonicCalculus.vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a)) x = 0 := by
  rw [(fun {U : Set D} hU R (Vr Vθ Vz : D → D)
      {a b : D → ComplexVector} (hab : EqOn a b U) {x : D} (hx : x ∈ U) ↦ show HarmonicCalculus.cylindricalDivergence R Vr Vθ Vz a x =
        HarmonicCalculus.cylindricalDivergence R Vr Vθ Vz b x by
      have hA i : EqOn (a · i) (b · i) U :=
        fun y hy => congrFun (hab hy) i
      unfold HarmonicCalculus.cylindricalDivergence
      rw [HarmonicCalculus.along_congr hU (hA 0) hx,
        HarmonicCalculus.along_congr hU (hA 1) hx,
        HarmonicCalculus.along_congr hU (hA 2) hx, hab hx]) G.isOpen R Vr Vθ Vz
    (fun y hy => (cylindricalCurl_vectorPotential G hK hΦ ha hn ht hy).symm) hx]
  exact divergence_curl_zero G (vectorPotential_contDiffOn G K hΦ ha hn) hx

end Realization

section Longitudinal

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

variable {s : StripData D} {w : ℕ → D → ℝ} {α κ : ℝ}
  {R : D → ℝ} {Vr Vθ Vz : ℕ → D → D} {K : ℕ → ℝ}
  {Φ : ℕ → D → ℝ} {a : ℕ → D → ComplexVector}

end Longitudinal

section WaveClasses

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {P : ℕ → D → ℝ} {α κ : ℝ}
  {R : D → ℝ} {Vr Vθ Vz : ℕ → D → D} {K : ℕ → ℝ}
  {Φ : ℕ → D → ℝ} {a : ℕ → D → ComplexVector}

end WaveClasses

section Support

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem coefficient_tsupport_subset R Vr Vθ Vz
    Φ (a : D → ComplexVector) :
    tsupport (coefficient R Vr Vθ Vz Φ a) ⊆ tsupport a := by
  apply closure_mono
  intro x hx ha
  apply hx
  simp [coefficient, normalCoefficient, normalCross, ha]

theorem cylindricalCurl_tsupport_subset R Vr Vθ Vz
    (B : D → ComplexVector) : tsupport (cylindricalCurl R Vr Vθ Vz B) ⊆ tsupport B := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have he : B =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
  apply hx
  ext i
  fin_cases i <;> simp [cylindricalCurl, HarmonicCalculus.along, (fun i ↦ show fderiv ℝ (B · i) x = 0 by
      rw [(show (B · i) =ᶠ[𝓝 x] fun _ => 0 by
          filter_upwards [he] with y hy
          exact congrFun hy i).fderiv_eq]
      simp), (he.eq_of_nhds : B x = 0)]

end Support

section PhysicalCurl

open ProblemStatement

variable {s : StripData SpaceTime} {w : ℕ → SpaceTime → ℝ} {α : ℝ}
  {B : ℕ → VelocityField} {K : ℕ → ℝ}

end PhysicalCurl

end NavierStokes.CurlClassBounds
