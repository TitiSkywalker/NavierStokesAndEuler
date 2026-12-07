module

public import NavierStokes.PrimaryCopyBridge
public import NavierStokes.PrimaryPulseBounds
public import NavierStokes.CopyAngularInvariance
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.CommonCoverClass
public import NavierStokes.CommonCoverSolve
public import NavierStokes.CopySolveCompatibility
public import NavierStokes.LinearWaveBounds
public import NavierStokes.PrimaryODE

@[expose] public section

/-!
# Particular waves from the actual forced copy-path solve

The estimates below apply to the Volterra solution itself. Endpoint rescaling
proves bounds for full joint derivatives, so no fixed-time to joint-smoothness
inference or assumed output class is used. The source envelope stays explicit
along the whole integration path.
-/

noncomputable section

namespace NavierStokes.ParticularWaveBounds

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace BigOperators
open PrimaryPulseBounds

section JointEstimate

variable {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Full joint parameter and endpoint jets of the actual zero-entry forced
solution. The factor `w` is frozen at the parameter being estimated; no
regularity or derivative bound on this majorant is required. -/
theorem forced_joint_jet_bound
    {L S K μ w : ℝ} (_hL : 0 < L) (hS : 1 ≤ S) (hK : 1 ≤ K) (hμ : 0 ≤ μ)
    (hw : 0 ≤ w) (hslot : L ≤ K * S) (hExp : Real.exp (μ * L) ≤ K)
    (U : Set Q) (V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V) (hI : Icc 0 L ⊆ V)
    (A : Q × ℝ → H →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A (U ×ˢ V))
    (P rate : ℝ → ℝ) (hP : ∀ t, 0 < P t)
    (hdP : ∀ t, HasDerivAt P (rate t * P t) t)
    (f : Q × ℝ → H) (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {p : Q} (hp : p ∈ U) {t : ℝ} (ht : t ∈ Icc 0 L)
    (henergy : ∀ v ∈ Icc 0 L, ∀ x : H,
      ⟪x, A (p, v) x⟫_ℝ ≤ (rate v + μ) * ‖x‖ ^ 2)
    (m N : ℕ)
    (hjets : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j A (p, v)‖ ≤ K * S ^ m)
    (hfjets : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j f (p, v)‖ ≤ w * K * S ^ m * P v)
    (j : ℕ) (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j
      (JointODE.reparamSolution 0 A (fun _ => 0) f) (p, t)‖ ≤
      w * ((2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3) ^ (j + 1) *
        S ^ ((m + 2) * (j + 1)) * P t := by
  let K' := rescaleConstant N K
  have hKK' : K ≤ K' := le_rescaleConstant N K
  have hK' : 1 ≤ K' := hK.trans hKK'
  have hKS : 1 ≤ K * S := one_le_mul_of_one_le_of_one_le hK hS
  have hz : (p, t) ∈ U ×ˢ Icc 0 L := ⟨hp, ht⟩
  let Ω := (JointODE.timeMap (P := Q) 0) ⁻¹' (U ×ˢ V)
  have hΩ : IsOpen Ω := (hU.prod hV).preimage (JointODE.contDiff_timeMap 0).continuous
  have hsubset : ({(p, t)} : Set (Q × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨z, σ⟩ ⟨hz', hσ⟩
    have heq : z = (p, t) := mem_singleton_iff.mp hz'
    subst z
    exact ⟨hp, hI (JointODE.affineTime_mem ht hσ)⟩
  obtain ⟨O, T, hO, hT, hzO, hIT, hOT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩ hsubset
  have hpoint : (p, t) ∈ O := hzO (mem_singleton _)
  have hmap : MapsTo (JointODE.timeMap (P := Q) 0) (O ×ˢ T) (U ×ˢ V) := hOT
  have hAr : ContDiffOn ℝ ∞ (JointODE.rescale 0 A) (O ×ˢ T) :=
    JointODE.rescale_contDiffOn A hA hmap
  have hfr : ContDiffOn ℝ ∞ (JointODE.rescale 0 f) (O ×ˢ T) :=
    JointODE.rescale_contDiffOn f hf hmap
  have hinside (σ : Icc (0 : ℝ) 1) : σ.1 * t ∈ Icc 0 L := by
    simpa only [JointODE.affineTime, sub_zero, zero_add] using JointODE.affineTime_mem ht σ.2
  have hweight : ∀ σ, HasDerivAt (fun r => P (r * t))
      ((t * rate (σ * t)) * P (σ * t)) σ := by
    intro σ
    convert! (hdP (σ * t)).comp σ ((hasDerivAt_id σ).mul_const t) using 1
    ring
  have henergy' : ∀ σ : Icc (0 : ℝ) 1, ∀ x : H,
      ⟪x, JointODE.rescale 0 A ((p, t), σ) x⟫_ℝ ≤
        ((t * rate (σ * t)) + t * μ) * ‖x‖ ^ 2 := by
    intro σ x
    have hh := mul_le_mul_of_nonneg_left (henergy _ (hinside σ) x) ht.1
    convert! hh using 1
    · simp only [JointODE.rescale, JointODE.timeMap, JointODE.affineTime, sub_zero, zero_add,
        _root_.smul_apply, real_inner_smul_right]
    · ring
  have hAjet : ∀ k ≤ N, ∀ σ : Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun q => JointODE.rescale 0 A (q, σ)) (p, t)‖ ≤ K' * S ^ (m + 1) := by
    intro k hk σ
    have hσ : |(σ : ℝ)| ≤ 1 := by rw [abs_of_nonneg σ.2.1]; exact σ.2.2
    have hh := rescale_jet_bound (hU.prod hV) hA hσ
      (show timeLinear (σ : ℝ) (p, t) ∈ U ×ˢ V from ⟨hp, hI (hinside σ)⟩)
      (show 0 ≤ K * S ^ m by positivity) hKS
      (show |t| ≤ K * S by rw [abs_of_nonneg ht.1]; exact ht.2.trans hslot) hk
      (fun i hi => hjets i hi _ (hinside σ))
    have hconst : (2 : ℝ) ^ N * K ^ 2 ≤ K' := by
      dsimp [K', rescaleConstant]
      linarith
    calc
      _ ≤ (2 : ℝ) ^ N * (K * S) * (K * S ^ m) := by
        simpa only [JointODE.rescale, JointODE.timeMap, JointODE.affineTime, sub_zero, zero_add] using hh
      _ = ((2 : ℝ) ^ N * K ^ 2) * S ^ (m + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)
  have hxjet : ∀ k ≤ N,
      ‖iteratedFDeriv ℝ k (fun _ : Q × ℝ => (0 : H)) (p, t)‖ ≤
        w * K' * S ^ (m + 1) * P ((0 : ℝ) * t) := by
    intro k _
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, zero_mul]
    have hp0 := hP 0
    positivity
  have hfjet : ∀ k ≤ N, ∀ σ : Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun q => JointODE.rescale 0 f (q, σ)) (p, t)‖ ≤
        w * K' * S ^ (m + 1) * P ((σ : ℝ) * t) := by
    intro k hk σ
    have hσ : |(σ : ℝ)| ≤ 1 := by rw [abs_of_nonneg σ.2.1]; exact σ.2.2
    have hp0 := hP ((σ : ℝ) * t)
    have hh := rescale_jet_bound (hU.prod hV) hf hσ
      (show timeLinear (σ : ℝ) (p, t) ∈ U ×ˢ V from ⟨hp, hI (hinside σ)⟩)
      (show 0 ≤ w * K * S ^ m * P ((σ : ℝ) * t) by positivity) hKS
      (show |t| ≤ K * S by rw [abs_of_nonneg ht.1]; exact ht.2.trans hslot) hk
      (fun i hi => hfjets i hi _ (hinside σ))
    have hconst : (2 : ℝ) ^ N * K ^ 2 ≤ K' := by
      dsimp [K', rescaleConstant]
      linarith
    calc
      _ ≤ (2 : ℝ) ^ N * (K * S) * (w * K * S ^ m * P ((σ : ℝ) * t)) := by
        simpa only [JointODE.rescale, JointODE.timeMap, JointODE.affineTime, sub_zero, zero_add] using hh
      _ = w * ((2 : ℝ) ^ N * K ^ 2) * S ^ (m + 1) * P ((σ : ℝ) * t) := by
        rw [pow_succ]
        ring
      _ ≤ _ := by gcongr
  have hExp' : Real.exp ((t * μ) * ((1 : ℝ) - 0)) ≤ K' := by
    apply (Real.exp_le_exp.mpr (show (t * μ) * (1 - 0) ≤ μ * L by nlinarith [ht.2])).trans
    exact hExp.trans hKK'
  have hh := WeightedODEJets.norm_iteratedFDeriv_odeFamily_le_polynomial
    (a := 0) (b := 1) zero_le_one O T hO hT hIT
    (JointODE.rescale 0 A) (fun _ : Q × ℝ => (0 : H))
    (JointODE.rescale 0 f)
    hAr contDiffOn_const hfr hpoint (fun σ => t * rate (σ * t)) (fun σ => P (σ * t))
    (mul_nonneg ht.1 hμ) (fun σ => hP _) hweight henergy' hExp' hS hK' hw
    (show (1 : ℝ) - 0 ≤ K' * S by nlinarith) (m + 1) N hAjet hxjet hfjet j hj
    ⟨1, zero_le_one, le_rfl⟩
  simp only [one_mul] at hh ⊢
  exact hh


end JointEstimate

section FamilyEstimate

variable {ι : Type*} {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end FamilyEstimate

section EnvelopeTransfer

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {D : PhaseJetBounds.Domain ι E} {w : ι → E → ℝ} {f g : ι → E → F}

end EnvelopeTransfer

section AffineEvaluation

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Relative version of the affine higher chain rule. The affine map need
not be bounded at order zero, and `f` need only be smooth on its open domain. -/
theorem norm_jet_comp_affine {U : Set F} (hU : IsOpen U) {f : F → G}
    (hf : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] F) (c : F) {x : E}
    (hx : c + L x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (c + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (c + L x)‖ * ‖L‖ ^ j := by
  let V := (fun y : F => c + y) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hft : ContDiffOn ℝ ∞ (fun y : F => f (c + y)) V :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun _ hy => hy)
  simpa only [Function.comp_def, iteratedFDeriv_comp_add_left] using
    PhaseJetBounds.norm_jet_comp_linear hV hft L hx j

end AffineEvaluation

section CopyFamilies

open CommonCoverSolve
open TorusInverse

variable {ι : Type} {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end CopyFamilies

section CopyJointEstimate

open CommonCoverSolve TorusInverse

variable {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end CopyJointEstimate

section CopyClass

open CommonCoverSolve TorusInverse WeightedClasses

variable {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end CopyClass

section ControlData

open CommonCoverSolve TorusInverse WeightedClasses

variable {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Primitive data for the direct weighted Volterra estimate. No field in
this structure bounds a solution or assumes its differential equation. -/
structure CopyControl (s : StripData (P × Plane)) (α : ℝ)
    (d : ℕ → LinearData P V H) (g : ℕ → Geometry) (copy : ℕ → Frequency)
    (L : ℕ → ℝ) (W : ℕ → ℝ → ℝ) where
  slowDomain : Set P
  open_slow : IsOpen slowDomain
  domain : ∀ p ∈ s.domain, p.1 ∈ slowDomain
  coefficient_smooth : ∀ n, ContDiffOn ℝ ∞ (d n).coefficient (slowDomain ×ˢ univ)
  forcingMap_smooth : ∀ n, ContDiffOn ℝ ∞ (d n).forcingMap (slowDomain ×ˢ univ)
  source_smooth : ∀ n, ContDiffOn ℝ ∞ (d n).source (slowDomain ×ˢ univ)
  length_pos : ∀ n, 0 < L n
  current_slot : ∀ n p, p ∈ s.domain → ((g n).coordinates (copy n) p.2).2 ∈ Ioo 0 (L n)
  rate : ℕ → ℝ → ℝ
  envelope_pos : ∀ n v, 0 < W n v
  envelope_deriv : ∀ n v, HasDerivAt (W n) (rate n v * W n v) v
  errorRate : ℕ → ℝ
  errorRate_nonneg : ∀ n, 0 ≤ errorRate n
  constant : ℝ
  constant_ge_one : 1 ≤ constant
  coordinate_power : ℕ
  length_bound : ∀ n, L n ≤ constant * s.slow n
  exponential_bound : ∀ n, Real.exp (errorRate n * L n) ≤ constant
  coordinate_bound : ∀ n, CommonCoverClass.argumentCost (g n) ≤ constant * s.slow n ^ coordinate_power
  energy : ∀ n p, p ∈ s.domain → ∀ v ∈ Icc 0 (L n), ∀ x : H,
    ⟪x, (d n).coefficientAlong (g n) (copy n) (p, v) x⟫_ℝ ≤ (rate n v + errorRate n) * ‖x‖ ^ 2
  input_jets : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ n p, p ∈ s.domain →
    ∀ j ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ j ((d n).coefficientAlong (g n) (copy n)) (p, v)‖ ≤ C * s.growth n p ^ m ∧
      ‖iteratedFDeriv ℝ j ((d n).forcingAlong (g n) (copy n)) (p, v)‖ ≤
        (s.epsilon n ^ α * Real.sqrt (s.zeta p)) * C * s.growth n p ^ m * W n v

end ControlData

section CopyEquation

open CommonCoverSolve TorusInverse

variable {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Direction of increasing native slot time in common coordinates. -/
noncomputable def slotDirection (g : Geometry) : Plane :=
  (coverPower g.gap).symm (g.basis (0, 1))

theorem path_hasDerivAt (g : Geometry) (k : Frequency) (Y : Plane) (s : ℝ) :
    HasDerivAt (g.path k Y) (slotDirection g) s := by
  have he : g.path k Y = fun t => Y + (t - (g.coordinates k Y).2) • slotDirection g := by
    funext t
    rw [g.path_eq_shift]
    simp only [slotDirection, map_smul]
  rw [he]
  simpa only [one_smul, id_eq] using
    (((hasDerivAt_id s).sub_const (g.coordinates k Y).2).smul_const (slotDirection g)).const_add Y

noncomputable def nativePoint (g : Geometry) (k : Frequency) (p : P × Plane) : P × Plane :=
  (p.1, g.coordinates k p.2)

/-- The pressure coefficient is constructed from the solved tangent field,
the actual normal motion, and the source at the current common point. -/
noncomputable def copyPressureReal (t : TangentData P H) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (p : P × Plane) : ℝ :=
  TangentProjection.pressureCoefficient (t.normal (nativePoint g k p))
    (t.normalDot (nativePoint g k p)) (t.linearData.copySolve g hab k p)
    (t.action (nativePoint g k p) (t.linearData.copySolve g hab k p)) (t.source p)

noncomputable def copyPressure (t : TangentData P H) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (frequency : ℝ) (p : P × Plane) : ℂ :=
  Complex.I * (copyPressureReal t g hab k p : ℂ) / (frequency : ℂ)

end CopyEquation

section WeightedPressure

open WeightedClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : StripData E} {w : ℕ → E → ℝ} {α : ℝ}

end WeightedPressure

section PrincipalCancellation

open HarmonicCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def projectedPressure (frequency : ℝ)
    (N Ndot u action source : E → ProblemStatement.Space) (x : E) : ℂ :=
  Complex.I * (TangentProjection.pressureCoefficient
    (N x) (Ndot x) (u x) (action x) (source x) : ℂ) / (frequency : ℂ)

/-- The actual projected directional equation implies the exact principal
PDE cancellation. It works with any initial value and therefore also with
the nonzero homogeneous primary seed. -/
theorem principal_eq_neg_source_of_projected
    (ε frequency : ℝ) (hfrequency : frequency ≠ 0)
    (R F G Φ : E → ℝ) (Vr Vθ Vz Vf : E → E)
    (u Ndot action source : E → ProblemStatement.Space) {x : E}
    (hu : DifferentiableAt ℝ u x)
    (hdu : along Vf u x = TangentProjection.projectedRhs
      (phaseNormal R Vr Vθ Vz Φ x) (Ndot x) (u x) (action x) (source x)
      (ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2))
    (haction : CurlClassBounds.complexify (action x) =
      LinearWaveResidual.shear R F G Vr (fun y => CurlClassBounds.complexify (u y)) x) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ
      (fun y => CurlClassBounds.complexify (u y))
      (projectedPressure frequency (phaseNormal R Vr Vθ Vz Φ) Ndot u action source) x =
      -CurlClassBounds.complexify (source x) := by
  let N := phaseNormal R Vr Vθ Vz Φ x
  let c := TangentProjection.pressureCoefficient N (Ndot x) (u x) (action x) (source x)
  have hb := TangentProjection.pressure_cancellation N (Ndot x) (u x) (action x)
    (source x) (ε * frequency ^ 2 * ‖N‖ ^ 2)
  rw [← hdu] at hb
  have hp := TangentProjection.complex_pressure_sign (c : ℂ) (frequency : ℂ)
    (Complex.ofReal_ne_zero.mpr hfrequency)
  ext i
  have hi := congrArg (fun v => CurlClassBounds.complexify v i) hb
  simp only [ CurlClassBounds.complexify_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg] at hi
  have hd := LinearWaveResidual.along_map
    ((Complex.ofRealCLM).comp (EuclideanSpace.proj i)) Vf hu
  have ha := congrFun haction i
  change (action x i : ℂ) = _ at ha
  change along Vf (fun y => (u y i : ℂ)) x = _ at hd
  simp only [LinearWaveResidual.principal, CurlClassBounds.complexify_apply, Pi.neg_apply]
  rw [hd, ← ha]
  have hp' : phaseFactor frequency * (N i : ℂ) *
      projectedPressure frequency (phaseNormal R Vr Vθ Vz Φ) Ndot u action source x =
      -(c : ℂ) * (N i : ℂ) := by
    calc
      _ = ((Complex.I * (frequency : ℂ)) * (Complex.I * (c : ℂ) / (frequency : ℂ))) *
          (N i : ℂ) := by
        simp only [phaseFactor, projectedPressure, N]
        ring
      _ = _ := by rw [hp]
  change _ + _ + _ + phaseFactor frequency * (N i : ℂ) * _ = _
  rw [hp']
  simp only [Complex.ofReal_mul, neg_mul, c, N] at hi ⊢
  exact hi

end PrincipalCancellation

section ActualCopyWave

open CommonCoverSolve TorusInverse HarmonicCalculus WeightedClasses

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def copyVelocity (t : TangentData P ProblemStatement.Space) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (p : P × Plane) : ComplexVector :=
  CurlClassBounds.complexify (t.linearData.copySolve g hab k p)

theorem normalDot_complexify (N a : ProblemStatement.Space) :
    normalDot N (CurlClassBounds.complexify a) = (⟪N, a⟫_ℝ : ℂ) := by
  simp [normalDot, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The coefficient family to which the cutoff and exact-curl construction
is applied; neither velocity nor pressure is supplied as an output input. -/
private noncomputable def copyCoefficients (base : LinearWaveBounds.WaveCoefficients (P × Plane))
    (t : ℕ → TangentData P ProblemStatement.Space) (g : ℕ → Geometry)
    (copy : ℕ → Frequency) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) :
    LinearWaveBounds.WaveCoefficients (P × Plane) :=
  { base with
    amplitude := fun n => copyVelocity (t n) (g n) (hL n).le (copy n)
    pressure := fun n => copyPressure (t n) (g n) (hL n).le (copy n) (base.frequency n) }

end ActualCopyWave

section ModalConstruction

open PrimaryODE

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The explicit source projection in the two-dimensional moving frame. -/
noncomputable def frameForcingLinear (d : FrameData Q) (z : Q × ℝ) : PrimaryODE.Space →L[ℝ] PrimaryODE.State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => d.forcing (fun _ => f) z
    map_add' := by
      intro f g
      ext i
      fin_cases i <;>
        simp [FrameData.forcing, FrameData.forceX, FrameData.forceY, inner_add_right,
          MovingFrameODE.tail_add] <;> ring
    map_smul' := by
      intro c f
      ext i
      fin_cases i <;>
        simp [FrameData.forcing, FrameData.forceX, FrameData.forceY,
          inner_smul_right, MovingFrameODE.tail_smul] <;> ring }

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
@[simp] theorem frameForcingLinear_apply (d : FrameData Q) (f : Q × ℝ → PrimaryODE.Space) (z : Q × ℝ) :
    frameForcingLinear d z (f z) = d.forcing f z := rfl

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem forcing_eq_columns (d : FrameData Q) (f : Q × ℝ → PrimaryODE.Space) (z : Q × ℝ) :
    d.forcing f z = ∑ i : Fin 3, f z i • d.forcing (fun _ => ProblemStatement.coordinateVector i) z := by
  have hsum : (∑ i : Fin 3, f z i • ProblemStatement.coordinateVector i) = f z := by
    ext j
    fin_cases j <;> simp [ProblemStatement.coordinateVector, Fin.sum_univ_three]
  have hh := congrArg (frameForcingLinear d z) hsum
  simp only [map_sum, map_smul, frameForcingLinear_apply] at hh
  exact hh.symm

variable {ι : Type*}

end ModalConstruction

section ModalJetTransfer

open PrimaryODE

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl n

noncomputable def ambientJetConstant (N : ℕ) : ℝ :=
  2 ^ N * (‖(EuclideanSpace.proj (0 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖ +
    ‖(EuclideanSpace.proj (1 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖)

/-- Finite full-jet bound for actual reconstruction, suitable for a source
majorant whose edge exponent depends on the derivative order. -/
theorem ambient_jet_bound (d : FrameData Q) {T : Set (Q × ℝ)} (hT : IsOpen T)
    {u : Q × ℝ → PrimaryODE.State} (hu : ContDiffOn ℝ ∞ u T)
    (hc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (synthesisColumn d i) T)
    {x : Q × ℝ} (hx : x ∈ T) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {N j : ℕ} (hj : j ≤ N)
    (huj : ∀ k ≤ N, ‖iteratedFDeriv ℝ k u x‖ ≤ A)
    (hcj : ∀ i : Fin 2, ∀ k ≤ N, ‖iteratedFDeriv ℝ k (synthesisColumn d i) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y => d.ambient y (u y)) x‖ ≤ ambientJetConstant N * A * B := by
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => u y i) T :=
    (EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hcompj (i : Fin 2) (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDeriv ℝ k (fun y => u y i) x‖ ≤ ‖(EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ)‖ * A := by
    change ‖iteratedFDeriv ℝ k ((EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ) ∘ u) x‖ ≤ _
    rw [(EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).iteratedFDeriv_comp_left (hu.contDiffAt (hT.mem_nhds hx)) (nat_le_infty k)]
    exact ((EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (huj k hk) (norm_nonneg _))
  have hb (i : Fin 2) := smul_jet_bound hT (hcomp i) (hc i) hx hj
    (mul_nonneg (norm_nonneg _) hA) hB (hcompj i) (hcj i)
  have he : (fun y => d.ambient y (u y)) = fun y =>
      u y 0 • synthesisColumn d 0 y + u y 1 • synthesisColumn d 1 y := by
    funext y
    exact ambient_eq_synthesis d y (u y)
  rw [he]
  change ‖iteratedFDeriv ℝ j ((fun y => u y 0 • synthesisColumn d 0 y) +
    (fun y => u y 1 • synthesisColumn d 1 y)) x‖ ≤ _
  rw [iteratedFDeriv_add_apply
    (f := fun y => u y 0 • synthesisColumn d 0 y)
    (g := fun y => u y 1 • synthesisColumn d 1 y)
    (((hcomp 0).smul (hc 0)).contDiffAt (hT.mem_nhds hx) |>.of_le (nat_le_infty j))
    (((hcomp 1).smul (hc 1)).contDiffAt (hT.mem_nhds hx) |>.of_le (nat_le_infty j))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun y => u y 0 • synthesisColumn d 0 y) x‖ +
        ‖iteratedFDeriv ℝ j (fun y => u y 1 • synthesisColumn d 1 y) x‖ := norm_add_le _ _
    _ ≤ 2 ^ N * (‖(EuclideanSpace.proj (0 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖ * A) * B +
        2 ^ N * (‖(EuclideanSpace.proj (1 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖ * A) * B := add_le_add (hb 0) (hb 1)
    _ = _ := by unfold ambientJetConstant; ring

end ModalJetTransfer

section ActualModalCopy

open CommonCoverSolve TorusInverse

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Full current-copy derivatives from the modal ODE and genuine frame
reconstruction. The reference-energy hypothesis concerns the actual
two-dimensional modal coefficient, never the ambient projected operator. -/
theorem copySolve_jet_bound_from_modal
    (d : PrimaryODE.FrameData (P × ℝ)) (t : TangentData P ProblemStatement.Space)
    (harmonic : ℤ) (g : Geometry) (copy : Frequency)
    {L S K μ w : ℝ} (hL : 0 < L) (hS : 1 ≤ S) (hK : 1 ≤ K) (hμ : 0 ≤ μ) (hw : 0 ≤ w)
    (hslot : L ≤ K * S) (hExp : Real.exp (μ * L) ≤ K)
    (Ω : Set (P × Plane)) (I : Set ℝ) (hΩ : IsOpen Ω) (hI : IsOpen I) (hLI : Icc 0 L ⊆ I)
    (bridge : PrimaryCopyBridge.Inputs d t harmonic g copy Ω 0 L)
    (hA : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic) (Ω ×ˢ I))
    (hf : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).forcing
      (PrimaryCopyBridge.copySource t.source g copy)) (Ω ×ˢ I))
    (hc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (synthesisColumn (PrimaryCopyBridge.copyFrame d g copy) i) (Ω ×ˢ I))
    (W rate : ℝ → ℝ) (hW : ∀ v, 0 < W v) (hdW : ∀ v, HasDerivAt W (rate v * W v) v)
    {p : P × Plane} (hp : p ∈ Ω) (heta : (g.coordinates copy p.2).2 ∈ Ioo 0 L)
    (henergy : ∀ v ∈ Icc 0 L, ∀ x : PrimaryODE.State,
      ⟪x, (PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic (p, v) x⟫_ℝ ≤
        (rate v + μ) * ‖x‖ ^ 2)
    (m N : ℕ)
    (hAj : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic) (p, v)‖ ≤ K * S ^ m)
    (hfj : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame d g copy).forcing
        (PrimaryCopyBridge.copySource t.source g copy)) (p, v)‖ ≤ w * K * S ^ m * W v)
    (hcj : ∀ i : Fin 2, ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j (synthesisColumn (PrimaryCopyBridge.copyFrame d g copy) i) (p, v)‖ ≤ K * S ^ m)
    (j : ℕ) (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (t.linearData.copySolve g hL.le copy) p‖ ≤
      ambientJetConstant N *
        (w * ((2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3) ^ (N + 1) *
          S ^ ((m + 2) * (N + 1)) * W (g.coordinates copy p.2).2) *
        (K * S ^ m) * CommonCoverClass.argumentCost g ^ j := by
  let frame := PrimaryCopyBridge.copyFrame d g copy
  let A := frame.coefficient harmonic
  let f := frame.forcing (PrimaryCopyBridge.copySource t.source g copy)
  let u := JointODE.reparamSolution 0 A (fun _ => 0) f
  let T := Ω ×ˢ Ioo 0 L
  have hT : IsOpen T := hΩ.prod isOpen_Ioo
  have hus : ContDiffOn ℝ ∞ u T := by
    intro z hz
    exact (JointODE.reparamSolution_contDiffAt Ω I hΩ hI hLI A (fun _ => 0) f hA contDiffOn_const hf
      ⟨hz.1, hz.2.1.le, hz.2.2.le⟩).contDiffWithinAt
  have hcols (i : Fin 2) : ContDiffOn ℝ ∞ (synthesisColumn frame i) T :=
    (hc i).mono (prod_mono Subset.rfl (fun _ hv => hLI ⟨hv.1.le, hv.2.le⟩))
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => u y i) T :=
    (EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).contDiff.comp_contDiffOn hus
  have hps : ContDiffOn ℝ ∞ (PrimaryCopyBridge.reparamPath d t harmonic g copy 0) T := by
    apply (((hcomp 0).smul (hcols 0)).add ((hcomp 1).smul (hcols 1))).congr
    intro z hz
    exact ambient_eq_synthesis frame z (u z)
  let B := (2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (hK.trans (le_rescaleConstant N K)))
  let M := w * B ^ (N + 1) * S ^ ((m + 2) * (N + 1)) * W (g.coordinates copy p.2).2
  have hM : 0 ≤ M := by have := hW (g.coordinates copy p.2).2; dsimp [M]; positivity
  have huj : ∀ k ≤ N, ‖iteratedFDeriv ℝ k u (p, (g.coordinates copy p.2).2)‖ ≤ M := by
    intro k hk
    have hh := forced_joint_jet_bound hL hS hK hμ hw hslot hExp Ω I hΩ hI hLI A hA W rate hW hdW
      f hf hp ⟨heta.1.le, heta.2.le⟩ henergy m N hAj hfj k hk
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (hW _).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.add_le_add_right hk 1)) hw)
      (pow_le_pow_right₀ hS (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk 1)))
      (pow_nonneg (zero_le_one.trans hS) _) (by positivity)
  have hamb := ambient_jet_bound frame hT hus hcols (show (p, (g.coordinates copy p.2).2) ∈ T from ⟨hp, heta⟩)
    hM (show 0 ≤ K * S ^ m by positivity) hj huj (fun i k hk => hcj i k hk _ ⟨heta.1.le, heta.2.le⟩)
  have haff := norm_jet_comp_affine hT hps (CommonCoverClass.currentLinear P g)
    (CommonCoverClass.currentArgument (P := P) g copy 0)
    (by rw [← CommonCoverClass.currentArgument_affine]; exact ⟨hp, heta⟩) j
  simp_rw [← CommonCoverClass.currentArgument_affine] at haff
  have he := PrimaryCopyBridge.reparamCopy_iteratedFDeriv_eq d t harmonic g copy hL.le hΩ bridge
    (show p ∈ PrimaryCopyBridge.copyInterior g copy Ω 0 L from ⟨hp, heta⟩) j
  rw [← he]
  apply haff.trans
  exact mul_le_mul hamb
    (pow_le_pow_left₀ (norm_nonneg _) (CommonCoverClass.norm_currentLinear_le (P := P) g) j)
    (pow_nonneg (norm_nonneg _) _) (by unfold ambientJetConstant; positivity)

end ActualModalCopy

section ModalControl

open CommonCoverSolve TorusInverse WeightedClasses

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint smoothness of the actual copy solve from local modal data on a
neighborhood of the finite integration interval. -/
theorem copySolve_contDiffOn_from_modal
    (d : PrimaryODE.FrameData (P × ℝ)) (t : TangentData P ProblemStatement.Space)
    (harmonic : ℤ) (g : Geometry) (copy : Frequency)
    {L : ℝ} (hL : 0 < L) {Ω : Set (P × Plane)} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hLI : Icc 0 L ⊆ I)
    (bridge : PrimaryCopyBridge.Inputs d t harmonic g copy Ω 0 L)
    (hA : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic) (Ω ×ˢ I))
    (hf : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).forcing
      (PrimaryCopyBridge.copySource t.source g copy)) (Ω ×ˢ I))
    (hc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (synthesisColumn (PrimaryCopyBridge.copyFrame d g copy) i) (Ω ×ˢ I))
    (heta : ∀ p ∈ Ω, (g.coordinates copy p.2).2 ∈ Ioo 0 L) :
    ContDiffOn ℝ ∞ (t.linearData.copySolve g hL.le copy) Ω := by
  let frame := PrimaryCopyBridge.copyFrame d g copy
  let u := JointODE.reparamSolution 0 (frame.coefficient harmonic) (fun _ => 0)
    (frame.forcing (PrimaryCopyBridge.copySource t.source g copy))
  let T := Ω ×ˢ Ioo 0 L
  have hus : ContDiffOn ℝ ∞ u T := by
    intro z hz
    exact (JointODE.reparamSolution_contDiffAt Ω I hΩ hI hLI _ _ _ hA contDiffOn_const hf
      ⟨hz.1, hz.2.1.le, hz.2.2.le⟩).contDiffWithinAt
  have hcols (i : Fin 2) : ContDiffOn ℝ ∞ (synthesisColumn frame i) T :=
    (hc i).mono (prod_mono Subset.rfl (fun _ hv => hLI ⟨hv.1.le, hv.2.le⟩))
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => u y i) T :=
    (EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).contDiff.comp_contDiffOn hus
  have hpath : ContDiffOn ℝ ∞ (PrimaryCopyBridge.reparamPath d t harmonic g copy 0) T := by
    apply (((hcomp 0).smul (hcols 0)).add ((hcomp 1).smul (hcols 1))).congr
    intro z hz
    exact ambient_eq_synthesis frame z (u z)
  have hcurrent : ContDiff ℝ ∞ (CommonCoverClass.currentArgument (P := P) g copy) := by
    simpa only [← CommonCoverClass.currentArgument_affine] using
      (contDiff_const.add (CommonCoverClass.currentLinear P g).contDiff :
        ContDiff ℝ ∞ (fun p => CommonCoverClass.currentArgument (P := P) g copy 0 +
          CommonCoverClass.currentLinear P g p))
  have hh := hpath.comp hcurrent.contDiffOn (fun p hp => ⟨hp, heta p hp⟩)
  apply hh.congr
  intro p hp
  exact (PrimaryCopyBridge.reparamCopy_eq_copySolve d t harmonic g copy hL.le bridge hp
    ⟨(heta p hp).1.le, (heta p hp).2.le⟩).symm

/-- Input bounds for the genuine modal equation on every copy path. The
energy bound is in the two-dimensional modal state. The edge exponent in
`input_jets` may depend on the requested derivative order. -/
structure ModalCopyControl (s : StripData (P × Plane)) (α : ℝ)
    (d : ℕ → PrimaryODE.FrameData (P × ℝ)) (t : ℕ → TangentData P ProblemStatement.Space)
    (harmonic : ℤ) (g : ℕ → Geometry) (copy : ℕ → Frequency)
    (L : ℕ → ℝ) (W : ℕ → ℝ → ℝ) where
  interval : ℕ → Set ℝ
  open_interval : ∀ n, IsOpen (interval n)
  length_pos : ∀ n, 0 < L n
  contains_interval : ∀ n, Icc 0 (L n) ⊆ interval n
  bridge : ∀ n, PrimaryCopyBridge.Inputs (d n) (t n) harmonic (g n) (copy n) s.domain 0 (L n)
  coefficient_smooth : ∀ n, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d n) (g n) (copy n)).coefficient harmonic) (s.domain ×ˢ interval n)
  forcing_smooth : ∀ n, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d n) (g n) (copy n)).forcing
      (PrimaryCopyBridge.copySource (t n).source (g n) (copy n))) (s.domain ×ˢ interval n)
  columns_smooth : ∀ n (i : Fin 2), ContDiffOn ℝ ∞
    (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) (copy n)) i) (s.domain ×ˢ interval n)
  current_slot : ∀ n p, p ∈ s.domain → ((g n).coordinates (copy n) p.2).2 ∈ Ioo 0 (L n)
  rate : ℕ → ℝ → ℝ
  envelope_pos : ∀ n v, 0 < W n v
  envelope_deriv : ∀ n v, HasDerivAt (W n) (rate n v * W n v) v
  errorRate : ℕ → ℝ
  errorRate_nonneg : ∀ n, 0 ≤ errorRate n
  constant : ℝ
  constant_ge_one : 1 ≤ constant
  coordinate_power : ℕ
  length_bound : ∀ n, L n ≤ constant * s.slow n
  exponential_bound : ∀ n, Real.exp (errorRate n * L n) ≤ constant
  coordinate_bound : ∀ n, CommonCoverClass.argumentCost (g n) ≤ constant * s.slow n ^ coordinate_power
  energy : ∀ n p, p ∈ s.domain → ∀ v ∈ Icc 0 (L n), ∀ x : PrimaryODE.State,
    ⟪x, (PrimaryCopyBridge.copyFrame (d n) (g n) (copy n)).coefficient harmonic (p, v) x⟫_ℝ ≤
      (rate n v + errorRate n) * ‖x‖ ^ 2
  input_jets : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ n p, p ∈ s.domain →
    ∀ j ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d n) (g n) (copy n)).coefficient harmonic)
          (p, v)‖ ≤ C * s.growth n p ^ m ∧
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d n) (g n) (copy n)).forcing
          (PrimaryCopyBridge.copySource (t n).source (g n) (copy n))) (p, v)‖ ≤
        (s.epsilon n ^ α * Real.sqrt (s.zeta p)) * C * s.growth n p ^ m * W n v ∧
      ∀ i : Fin 2, ‖iteratedFDeriv ℝ j
        (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) (copy n)) i) (p, v)‖ ≤
          C * s.growth n p ^ m

end ModalControl

section LocalCopyEquation

open CommonCoverSolve TorusInverse HarmonicCalculus

variable {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Local version of the copy derivative identity. Continuity is required
only on the actual finite paths, and joint differentiability can be supplied
by the modal reconstruction theorem. -/
theorem along_copySolve_of_path (d : LinearData P V H) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) {Ω : Set (P × Plane)}
    (hA : ContinuousOn (d.coefficientAlong g k) (Ω ×ˢ Icc a b))
    (hf : ContinuousOn (d.forcingAlong g k) (Ω ×ˢ Icc a b))
    (p : P) (Y : Plane) (hp : (p, Y) ∈ Ω) (heta : (g.coordinates k Y).2 ∈ Icc a b)
    (hcopy : DifferentiableAt ℝ (d.copySolve g hab k) (p, Y)) :
    along (fun _ => ((0 : P), slotDirection g)) (d.copySolve g hab k) (p, Y) =
      d.coefficient (p, g.coordinates k Y) (d.copySolve g hab k (p, Y)) +
        d.forcingMap (p, g.coordinates k Y) (d.source (p, Y)) := by
  let v := (g.coordinates k Y).2
  have hpath : HasDerivAt (fun s => (p, g.path k Y s)) ((0 : P), slotDirection g) v :=
    (hasDerivAt_const v p).prodMk (path_hasDerivAt g k Y v)
  have hc : HasFDerivAt (d.copySolve g hab k)
      (fderiv ℝ (d.copySolve g hab k) (p, Y)) (p, g.path k Y v) := by
    simpa only [v, g.path_current] using hcopy.hasFDerivAt
  have hd : HasDerivAt (fun s => d.copySolve g hab k (p, g.path k Y s))
      (fderiv ℝ (d.copySolve g hab k) (p, Y) ((0 : P), slotDirection g)) v :=
    HasFDerivAt.comp_hasDerivAt (l := d.copySolve g hab k)
      (l' := fderiv ℝ (d.copySolve g hab k) (p, Y))
      (f := fun s => (p, g.path k Y s)) v hc hpath
  have hs := PrimaryCopyBridge.anchoredSolve_hasDerivAt_along d g hab k hA hf hp heta
  have hs' : HasDerivAt (fun s => d.copySolve g hab k (p, g.path k Y s))
      (d.coefficientAlong g k ((p, Y), v) (d.anchoredSolve g hab k (p, Y) v) +
        d.forcingAlong g k ((p, Y), v)) v := by
    simpa only [LinearData.copySolve_path] using hs
  simpa only [along, LinearData.coefficientAlong, LinearData.forcingAlong,
    LinearData.copySolve, v, g.path_current, Prod.mk.eta] using hd.unique hs'

/-- Principal cancellation using only continuity along finite paths and
the actual local derivative of the copy solve. -/
theorem copySolve_principal_of_path (t : TangentData P ProblemStatement.Space) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) {Ω : Set (P × Plane)}
    (hA : ContinuousOn (t.linearData.coefficientAlong g k) (Ω ×ˢ Icc a b))
    (hf : ContinuousOn (t.linearData.forcingAlong g k) (Ω ×ˢ Icc a b))
    (ε frequency : ℝ) (hfrequency : frequency ≠ 0)
    (R F G Φ : P × Plane → ℝ) (Vr Vθ Vz : P × Plane → P × Plane)
    (p : P) (Y : Plane) (hp : (p, Y) ∈ Ω) (heta : (g.coordinates k Y).2 ∈ Icc a b)
    (hu : DifferentiableAt ℝ (t.linearData.copySolve g hab k) (p, Y))
    (hN : phaseNormal R Vr Vθ Vz Φ (p, Y) = t.normal (p, g.coordinates k Y))
    (hδ : t.damping (p, g.coordinates k Y) =
      ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ (p, Y)‖ ^ 2)
    (hK : CurlClassBounds.complexify
        (t.action (p, g.coordinates k Y) (t.linearData.copySolve g hab k (p, Y))) =
      LinearWaveResidual.shear R F G Vr (copyVelocity t g hab k) (p, Y)) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz
      (fun _ => ((0 : P), slotDirection g)) Φ (copyVelocity t g hab k)
      (copyPressure t g hab k frequency) (p, Y) = -CurlClassBounds.complexify (t.source (p, Y)) := by
  have hd := along_copySolve_of_path t.linearData g hab k hA hf p Y hp heta hu
  simp only [TangentData.linearData, negativeTangentProjection_apply,
    ← sub_eq_add_neg, TangentODE.projectedOperator_apply] at hd
  have hdu : along (fun _ => ((0 : P), slotDirection g)) (t.linearData.copySolve g hab k) (p, Y) =
      TangentProjection.projectedRhs (phaseNormal R Vr Vθ Vz Φ (p, Y))
        (t.normalDot (p, g.coordinates k Y)) (t.linearData.copySolve g hab k (p, Y))
        (t.action (p, g.coordinates k Y) (t.linearData.copySolve g hab k (p, Y)))
        (t.source (p, Y)) (ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ (p, Y)‖ ^ 2) := by
    rw [← hδ, hN]
    exact hd
  have hh := principal_eq_neg_source_of_projected ε frequency hfrequency R F G Φ Vr Vθ Vz
    (fun _ => ((0 : P), slotDirection g)) (t.linearData.copySolve g hab k)
    (fun z => t.normalDot (nativePoint g k z))
    (fun z => t.action (nativePoint g k z) (t.linearData.copySolve g hab k z)) t.source hu hdu hK
  ext i
  have hi := congrFun hh i
  simp only [LinearWaveResidual.principal, projectedPressure, copyPressure, copyPressureReal,
    nativePoint, hN, Pi.neg_apply] at hi ⊢
  exact hi

end LocalCopyEquation

section ModalTangency

open CommonCoverSolve TorusInverse HarmonicCalculus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- Tangency of the actual copy solve follows from frame reconstruction
and uniqueness, including at both endpoints of the finite path. -/
theorem copyVelocity_tangent_of_modal
    (d : PrimaryODE.FrameData (P × ℝ)) (t : TangentData P ProblemStatement.Space)
    (harmonic : ℤ) (g : Geometry) (k : Frequency) {a b : ℝ} (hab : a ≤ b)
    {Ω : Set (P × Plane)} (bridge : PrimaryCopyBridge.Inputs d t harmonic g k Ω a b)
    {p : P × Plane} (hp : p ∈ Ω) (heta : (g.coordinates k p.2).2 ∈ Icc a b) :
    normalDot (t.normal (nativePoint g k p)) (copyVelocity t g hab k p) = 0 := by
  have ht := PrimaryCopyBridge.reconstructedPath_tangent d t harmonic g k hab bridge hp heta
  rw [PrimaryCopyBridge.reconstructedPath_eq_anchoredSolve d t harmonic g k hab bridge hp heta] at ht
  rw [copyVelocity, normalDot_complexify]
  have hr : ⟪t.normal (nativePoint g k p), t.linearData.copySolve g hab k p⟫_ℝ = 0 := by
    simpa only [nativePoint, LinearData.copySolve, Prod.mk.eta] using ht
  rw [hr, Complex.ofReal_zero]

end ModalTangency

section ComplexSources

open CommonCoverSolve TorusInverse HarmonicCalculus WeightedClasses

noncomputable def realPart : ComplexVector →L[ℝ] ProblemStatement.Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => !₂[(a 0).re, (a 1).re, (a 2).re]
    map_add' := by intro a b; ext i; fin_cases i <;> simp
    map_smul' := by intro c a; ext i; fin_cases i <;> simp }

noncomputable def imagPart : ComplexVector →L[ℝ] ProblemStatement.Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => !₂[(a 0).im, (a 1).im, (a 2).im]
    map_add' := by intro a b; ext i; fin_cases i <;> simp
    map_smul' := by intro c a; ext i; fin_cases i <;> simp }

@[simp] theorem realPart_apply (a : ComplexVector) (i : Fin 3) : realPart a i = (a i).re := by fin_cases i <;> rfl
@[simp] theorem imagPart_apply (a : ComplexVector) (i : Fin 3) : imagPart a i = (a i).im := by fin_cases i <;> rfl

noncomputable def complexScale (c : ℂ) : ComplexVector →L[ℝ] ComplexVector :=
  ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.mul ℝ ℂ) c).comp (ContinuousLinearMap.proj i)

@[simp] theorem complexScale_apply (c : ℂ) (a : ComplexVector) : complexScale c a = c • a := rfl

theorem complex_parts (a : ComplexVector) :
    CurlClassBounds.complexify (realPart a) + Complex.I • CurlClassBounds.complexify (imagPart a) = a := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, CurlClassBounds.complexify_apply, realPart_apply,
    imagPart_apply, smul_eq_mul]
  rw [mul_comm, Complex.re_add_im]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def realData (t : TangentData P ProblemStatement.Space)
    (source : P × Plane → ComplexVector) : TangentData P ProblemStatement.Space :=
  { t with source := fun p => realPart (source p) }

noncomputable def imagData (t : TangentData P ProblemStatement.Space)
    (source : P × Plane → ComplexVector) : TangentData P ProblemStatement.Space :=
  { t with source := fun p => imagPart (source p) }

/-- The actual particular coefficient for an arbitrary complex harmonic
source, obtained from two real Volterra solves with the same geometry. -/
noncomputable def complexCopyVelocity (t : TangentData P ProblemStatement.Space)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) (p : P × Plane) : ComplexVector :=
  copyVelocity (realData t source) g hab copy p +
    Complex.I • copyVelocity (imagData t source) g hab copy p

noncomputable def complexCopyPressure (t : TangentData P ProblemStatement.Space)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) (frequency : ℝ) (p : P × Plane) : ℂ :=
  copyPressure (realData t source) g hab copy frequency p +
    Complex.I * copyPressure (imagData t source) g hab copy frequency p

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Function-level equations keep the finite-path solver opaque when the
principal operator is assembled. -/
theorem complexCopyVelocity_eq_parts (t : TangentData P ProblemStatement.Space)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) :
    complexCopyVelocity t source g hab copy = fun x =>
      copyVelocity (realData t source) g hab copy x +
        Complex.I • copyVelocity (imagData t source) g hab copy x := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem complexCopyPressure_eq_parts (t : TangentData P ProblemStatement.Space)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) (frequency : ℝ) :
    complexCopyPressure t source g hab copy frequency = fun x =>
      copyPressure (realData t source) g hab copy frequency x +
        Complex.I * copyPressure (imagData t source) g hab copy frequency x := rfl

theorem copyVelocity_component_differentiable (t : TangentData P ProblemStatement.Space)
    (g : Geometry) {a b : ℝ} (hab : a ≤ b) (copy : Frequency) {p : P × Plane}
    (hu : DifferentiableAt ℝ (t.linearData.copySolve g hab copy) p) (i : Fin 3) :
    DifferentiableAt ℝ (fun z => copyVelocity t g hab copy z i) p :=
  (((ContinuousLinearMap.proj i : ComplexVector →L[ℝ] ℂ).comp CurlClassBounds.complexify).differentiableAt
    (x := t.linearData.copySolve g hab copy p)).comp p hu

noncomputable def complexCopyCoefficients (base : LinearWaveBounds.WaveCoefficients (P × Plane))
    (t : ℕ → TangentData P ProblemStatement.Space) (source : ℕ → P × Plane → ComplexVector)
    (g : ℕ → Geometry) (copy : ℕ → Frequency) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) :
    LinearWaveBounds.WaveCoefficients (P × Plane) :=
  { base with
    amplitude := fun n => complexCopyVelocity (t n) (source n) (g n) (hL n).le (copy n)
    pressure := fun n => complexCopyPressure (t n) (source n) (g n) (hL n).le (copy n) (base.frequency n) }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complex linearity of the displayed principal operator. The directional
derivative terms are differentiated before the algebraic combination. -/
theorem principal_add_smul (ε frequency : ℝ) (R F G Φ : E → ℝ) (Vr Vθ Vz Vf : E → E)
    (a b : E → ComplexVector) (p q : E → ℂ) (c : ℂ) {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y => b y i) x) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ
      (fun y => a y + c • b y) (fun y => p y + c * q y) x =
      LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ a p x +
        c • LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ b q x := by
  ext i
  have hcb : DifferentiableAt ℝ (fun y => c * b y i) x := (differentiableAt_const c).mul (hb i)
  have hd : along Vf (fun y => a y i + c * b y i) x =
      along Vf (fun y => a y i) x + c * along Vf (fun y => b y i) x := by
    rw [along_add Vf (ha i) hcb, along_const_mul Vf c (hb i)]
  simp only [LinearWaveResidual.principal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hd]
  fin_cases i <;> simp [LinearWaveResidual.shear] <;> ring

theorem principal_parts_cancel (ε frequency : ℝ) (R F G Φ : E → ℝ)
    (Vr Vθ Vz Vf : E → E) (a b : E → ComplexVector) (p q : E → ℂ)
    (u v : ComplexVector) {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y => b y i) x)
    (hra : LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ a p x = -u)
    (hrb : LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ b q x = -v) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ
      (fun y => a y + Complex.I • b y) (fun y => p y + Complex.I * q y) x =
        -(u + Complex.I • v) := by
  rw [principal_add_smul ε frequency R F G Φ Vr Vθ Vz Vf a b p q Complex.I ha hb, hra, hrb]
  simp only [smul_neg, neg_add]

theorem shear_at_constant (R F G : E → ℝ) (Vr : E → E)
    (a : E → ComplexVector) (x : E) :
    LinearWaveResidual.shear R F G Vr (fun _ => a x) x =
      LinearWaveResidual.shear R F G Vr a x := rfl

/-- The same exact cancellation with regularity required only along the
actual finite copy paths. -/
theorem complexCopy_principal_of_path (t : TangentData P ProblemStatement.Space)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) {Ω : Set (P × Plane)}
    (hA : ContinuousOn (t.linearData.coefficientAlong g copy) (Ω ×ˢ Icc a b))
    (hfr : ContinuousOn ((realData t source).linearData.forcingAlong g copy) (Ω ×ˢ Icc a b))
    (hfi : ContinuousOn ((imagData t source).linearData.forcingAlong g copy) (Ω ×ˢ Icc a b))
    (ε frequency : ℝ) (hfrequency : frequency ≠ 0)
    (R F G Φ : P × Plane → ℝ) (Vr Vθ Vz : P × Plane → P × Plane)
    (p : P) (Y : Plane) (hp : (p, Y) ∈ Ω) (heta : (g.coordinates copy Y).2 ∈ Icc a b)
    (hur : DifferentiableAt ℝ ((realData t source).linearData.copySolve g hab copy) (p, Y))
    (hui : DifferentiableAt ℝ ((imagData t source).linearData.copySolve g hab copy) (p, Y))
    (hN : phaseNormal R Vr Vθ Vz Φ (p, Y) = t.normal (p, g.coordinates copy Y))
    (hδ : t.damping (p, g.coordinates copy Y) =
      ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ (p, Y)‖ ^ 2)
    (hK : ∀ v : ProblemStatement.Space,
      CurlClassBounds.complexify (t.action (p, g.coordinates copy Y) v) =
        LinearWaveResidual.shear R F G Vr (fun _ => CurlClassBounds.complexify v) (p, Y)) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz
      (fun _ => ((0 : P), slotDirection g)) Φ (complexCopyVelocity t source g hab copy)
      (complexCopyPressure t source g hab copy frequency) (p, Y) = -source (p, Y) := by
  rw [complexCopyVelocity_eq_parts, complexCopyPressure_eq_parts]
  have hr := copySolve_principal_of_path (realData t source) g hab copy hA hfr ε frequency hfrequency R F G Φ Vr Vθ Vz
    p Y hp heta hur hN hδ (
      (hK ((realData t source).linearData.copySolve g hab copy (p, Y))).trans
        (shear_at_constant R F G Vr (copyVelocity (realData t source) g hab copy) (p, Y)))
  have hi := copySolve_principal_of_path (imagData t source) g hab copy hA hfi ε frequency hfrequency R F G Φ Vr Vθ Vz
    p Y hp heta hui hN hδ (
      (hK ((imagData t source).linearData.copySolve g hab copy (p, Y))).trans
        (shear_at_constant R F G Vr (copyVelocity (imagData t source) g hab copy) (p, Y)))
  have hvr := copyVelocity_component_differentiable (realData t source) g hab copy (p := (p, Y)) hur
  have hvi := copyVelocity_component_differentiable (imagData t source) g hab copy (p := (p, Y)) hui
  have hc := principal_parts_cancel ε frequency R F G Φ Vr Vθ Vz
    (fun _ => ((0 : P), slotDirection g)) (copyVelocity (realData t source) g hab copy) (copyVelocity (imagData t source) g hab copy)
    (copyPressure (realData t source) g hab copy frequency) (copyPressure (imagData t source) g hab copy frequency)
    (CurlClassBounds.complexify ((realData t source).source (p, Y))) (CurlClassBounds.complexify ((imagData t source).source (p, Y)))
    (x := (p, Y)) hvr hvi hr hi
  have hparts : CurlClassBounds.complexify ((realData t source).source (p, Y)) +
      Complex.I • CurlClassBounds.complexify ((imagData t source).source (p, Y)) = source (p, Y) :=
    complex_parts (source (p, Y))
  exact hc.trans (congrArg Neg.neg hparts)

end ComplexSources

section ConstructedWave

open CommonCoverSolve TorusInverse HarmonicCalculus WeightedClasses LinearWaveBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def zeroAmplitudes (base : WaveCoefficients (P × Plane)) : WaveCoefficients (P × Plane) :=
  { base with amplitude := fun _ _ => 0, pressure := fun _ _ => 0 }

/-- Matches of primitive physical geometry with the native projected ODE.
The action equality is required for every vector, not just the solution. -/
structure CopyGeometryMatch (s : StripData (P × Plane)) (dirs : GraphDirections (P × Plane))
    (base : WaveCoefficients (P × Plane)) (t : ℕ → TangentData P ProblemStatement.Space)
    (g : ℕ → Geometry) (copy : ℕ → Frequency) : Prop where
  normal : ∀ n x, x ∈ s.domain → base.normal s dirs n x = (t n).normal (nativePoint (g n) (copy n) x)
  damping : ∀ n x, x ∈ s.domain → (t n).damping (nativePoint (g n) (copy n) x) =
    s.epsilon n * base.frequency n ^ 2 * ‖base.normal s dirs n x‖ ^ 2
  fast : ∀ n, dirs.fastScale n • dirs.fast = ((0 : P), slotDirection (g n))
  action : ∀ n x, x ∈ s.domain → ∀ v : ProblemStatement.Space,
    CurlClassBounds.complexify ((t n).action (nativePoint (g n) (copy n) x) v) =
      LinearWaveResidual.shear (base.radius n) (base.frequencyBase n) (base.axialBase n)
        (dirs.radialField n) (fun _ => CurlClassBounds.complexify v) x

end ConstructedWave

section AngularAndCurl

open CommonCoverSolve TorusInverse HarmonicCalculus WeightedClasses LinearWaveBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

end AngularAndCurl

section RealityAndSupport

open CommonCoverSolve TorusInverse HarmonicCalculus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Support is propagated along the actual earlier-point path. Pointwise
vanishing of the source at only the current point is not used. -/
theorem complexCopyVelocity_zero_of_path (t : TangentData P ProblemStatement.Space)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k : Frequency) (p : P) (Y : Plane)
    (hf : ∀ v ∈ Icc a b, f (p, g.path k Y v) = 0) :
    complexCopyVelocity t f g hab k (p, Y) = 0 := by
  have hr := (realData t f).linearData.copySolve_zero_of_source_zero g hab k p Y
    (fun v hv => by change realPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
  have hi := (imagData t f).linearData.copySolve_zero_of_source_zero g hab k p Y
    (fun v hv => by change imagPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
  simp only [complexCopyVelocity, copyVelocity, hr, hi, map_zero, smul_zero, add_zero]

theorem copyPressure_zero_of_path (t : TangentData P ProblemStatement.Space) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (frequency : ℝ) (p : P) (Y : Plane)
    (hf : ∀ v ∈ Icc a b, t.source (p, g.path k Y v) = 0)
    (hcurrent : t.source (p, Y) = 0) : copyPressure t g hab k frequency (p, Y) = 0 := by
  have hu := t.linearData.copySolve_zero_of_source_zero g hab k p Y hf
  simp [copyPressure, copyPressureReal, hu, hcurrent, TangentProjection.pressureCoefficient]

theorem complexCopyPressure_zero_of_path (t : TangentData P ProblemStatement.Space)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k : Frequency) (frequency : ℝ) (p : P) (Y : Plane)
    (hf : ∀ v ∈ Icc a b, f (p, g.path k Y v) = 0)
    (heta : (g.coordinates k Y).2 ∈ Icc a b) :
    complexCopyPressure t f g hab k frequency (p, Y) = 0 := by
  have hcurrent : f (p, Y) = 0 := by simpa only [g.path_current] using hf _ heta
  have hr := copyPressure_zero_of_path (realData t f) g hab k frequency p Y
    (fun v hv => by change realPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
    (by change realPart (f (p, Y)) = 0; rw [hcurrent, map_zero])
  have hi := copyPressure_zero_of_path (imagData t f) g hab k frequency p Y
    (fun v hv => by change imagPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
    (by change imagPart (f (p, Y)) = 0; rw [hcurrent, map_zero])
  simp only [complexCopyPressure, hr, hi, mul_zero, add_zero]

end RealityAndSupport

section CommonTorus

open CommonCoverSolve TorusInverse HarmonicCalculus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem copyVelocity_deck (t : TangentData P ProblemStatement.Space) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k m : Frequency) (p : P) (hp : PeriodicAt t.source p) (Y : Plane) :
    copyVelocity t g hab (k + coverIndex g.gap m) (p, Y + TorusAverages.latticePoint m) =
      copyVelocity t g hab k (p, Y) := by
  unfold copyVelocity
  rw [t.linearData.copySolve_deck g hab k m p hp Y]

theorem copyPressure_deck (t : TangentData P ProblemStatement.Space) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k m : Frequency) (frequency : ℝ)
    (p : P) (hp : PeriodicAt t.source p) (Y : Plane) :
    copyPressure t g hab (k + coverIndex g.gap m) frequency (p, Y + TorusAverages.latticePoint m) =
      copyPressure t g hab k frequency (p, Y) := by
  simp only [copyPressure, copyPressureReal, nativePoint, g.coordinates_deck,
    t.linearData.copySolve_deck g hab k m p hp Y, hp Y m]

theorem complexCopyVelocity_deck (t : TangentData P ProblemStatement.Space)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k m : Frequency) (p : P) (hp : PeriodicAt f p) (Y : Plane) :
    complexCopyVelocity t f g hab (k + coverIndex g.gap m) (p, Y + TorusAverages.latticePoint m) =
      complexCopyVelocity t f g hab k (p, Y) := by
  have hr : PeriodicAt (realData t f).source p := fun Y m => congrArg realPart (hp Y m)
  have hi : PeriodicAt (imagData t f).source p := fun Y m => congrArg imagPart (hp Y m)
  simp only [complexCopyVelocity, copyVelocity_deck _ g hab k m p hr Y,
    copyVelocity_deck _ g hab k m p hi Y]

theorem complexCopyPressure_deck (t : TangentData P ProblemStatement.Space)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k m : Frequency) (frequency : ℝ) (p : P) (hp : PeriodicAt f p) (Y : Plane) :
    complexCopyPressure t f g hab (k + coverIndex g.gap m) frequency (p, Y + TorusAverages.latticePoint m) =
      complexCopyPressure t f g hab k frequency (p, Y) := by
  have hr : PeriodicAt (realData t f).source p := fun Y m => congrArg realPart (hp Y m)
  have hi : PeriodicAt (imagData t f).source p := fun Y m => congrArg imagPart (hp Y m)
  simp only [complexCopyPressure, copyPressure_deck _ g hab k m frequency p hr Y,
    copyPressure_deck _ g hab k m frequency p hi Y]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

noncomputable def periodizedCopies (g : Geometry) (κ : Plane → ℝ)
    (F : Frequency → P × Plane → H) (p : P × Plane) : H :=
  ∑' k : Frequency, κ (g.coordinates k p.2) • F k p

noncomputable def commonVelocity (t : TangentData P ProblemStatement.Space)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b) (κ : Plane → ℝ) :
    P × Plane → ComplexVector := periodizedCopies g κ (fun k => complexCopyVelocity t f g hab k)

noncomputable def commonPressure (t : TangentData P ProblemStatement.Space)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b) (κ : Plane → ℝ)
    (frequency : ℝ) : P × Plane → ℂ := periodizedCopies g κ (fun k => complexCopyPressure t f g hab k frequency)

end CommonTorus

section IsometricCoordinates

open WeightedClasses HarmonicCalculus LinearWaveBounds

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

noncomputable def reindexStrip (e : E ≃ₗᵢ[ℝ] F) (s : StripData F) : StripData E where
  domain := e ⁻¹' s.domain
  isOpen_domain := s.isOpen_domain.preimage e.continuous
  epsilon := s.epsilon
  epsilon_pos := s.epsilon_pos
  epsilon_le_one := s.epsilon_le_one
  slow := s.slow
  one_le_slow := s.one_le_slow
  delta := fun x => s.delta (e x)
  delta_pos := fun x hx => s.delta_pos (e x) hx
  zeta := fun x => s.zeta (e x)
  zeta_smooth := s.zeta_smooth.comp e.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)
  zeta_nonneg := fun x hx => s.zeta_nonneg (e x) hx

noncomputable def reindexVector (e : E ≃ₗᵢ[ℝ] F) (V : F → F) : E → E := fun x => e.symm (V (e x))

theorem along_reindex (e : E ≃ₗᵢ[ℝ] F) (V : F → F) {f : F → H} {x : E}
    (hf : DifferentiableAt ℝ f (e x)) :
    along (reindexVector e V) (fun y => f (e y)) x = along V f (e x) := by
  have hd := (hf.hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt).fderiv
  dsimp only [Function.comp_def] at hd
  unfold along reindexVector
  rw [hd]
  simp

theorem phaseNormal_reindex (e : E ≃ₗᵢ[ℝ] F) (R : F → ℝ) (Vr Vθ Vz : F → F)
    {Φ : F → ℝ} {x : E} (hΦ : DifferentiableAt ℝ Φ (e x)) :
    phaseNormal (fun y => R (e y)) (reindexVector e Vr) (reindexVector e Vθ) (reindexVector e Vz)
      (fun y => Φ (e y)) x = phaseNormal R Vr Vθ Vz Φ (e x) := by
  simp only [phaseNormal, along_reindex e _ hΦ]

noncomputable def reindexCoefficients (e : E ≃ₗᵢ[ℝ] F) (a : WaveCoefficients F) : WaveCoefficients E where
  radius n x := a.radius n (e x)
  radialBase n x := a.radialBase n (e x)
  frequencyBase n x := a.frequencyBase n (e x)
  axialBase n x := a.axialBase n (e x)
  phase n x := a.phase n (e x)
  amplitude n x := a.amplitude n (e x)
  pressure n x := a.pressure n (e x)
  frequency := a.frequency

noncomputable def reindexDirections (e : E ≃ₗᵢ[ℝ] F) (d : GraphDirections F) : GraphDirections E where
  radial := e.symm d.radial
  auxiliary := e.symm d.auxiliary
  axial := e.symm d.axial
  angular := e.symm d.angular
  slow := e.symm d.slow
  fast := e.symm d.fast
  radialScale := d.radialScale
  fastScale := d.fastScale
  radialProfile := fun x => d.radialProfile (e x)

theorem reindex_radialField (e : E ≃ₗᵢ[ℝ] F) (d : GraphDirections F) (n : ℕ) :
    (reindexDirections e d).radialField n = reindexVector e (d.radialField n) := by
  funext x
  simp only [GraphDirections.radialField, reindexDirections, reindexVector, map_add, map_smul]

theorem reindex_axialField (e : E ≃ₗᵢ[ℝ] F) (d : GraphDirections F) (s : StripData F) (n : ℕ) :
    (reindexDirections e d).axialField (reindexStrip e s) n = reindexVector e (d.axialField s n) := by
  funext x
  simp only [GraphDirections.axialField, reindexDirections, reindexStrip, reindexVector, map_smul]

theorem reindex_fastField (e : E ≃ₗᵢ[ℝ] F) (d : GraphDirections F) (n : ℕ) :
    (reindexDirections e d).fastField n = reindexVector e (d.fastField n) := by
  funext x
  simp only [GraphDirections.fastField, reindexDirections, reindexVector, map_smul]

/-- Explicit associator from `PressureStream.Lift S` to the common-copy
domain with slow parameter `P = ℝ × S`. -/
noncomputable def liftAssoc (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] :
    (ℝ × (S × TorusInverse.Plane)) ≃ₗᵢ[ℝ] ((ℝ × S) × TorusInverse.Plane) :=
  (LinearIsometryEquiv.prodAssoc ℝ ℝ S TorusInverse.Plane).symm

@[simp] theorem liftAssoc_apply (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    (x : ℝ × (S × TorusInverse.Plane)) : liftAssoc S x = ((x.1, x.2.1), x.2.2) := rfl

end IsometricCoordinates



end NavierStokes.ParticularWaveBounds
