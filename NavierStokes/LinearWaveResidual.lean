module

public import NavierStokes.TangentProjection
public import NavierStokes.HarmonicCalculus
public import NavierStokes.CylindricalResidual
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
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Std.Data.DTreeMap.Internal.Operations
open Complex

@[expose] public section

/-!
# Exact linear harmonic residual

Every differential operator uses an actual Fréchet derivative. The coefficient
field supplied to the linearization is arbitrary, so the formula also applies
to a curl-corrected coefficient without replacing it by its tangent principal
part. The angular direction is unscaled.
-/

noncomputable section

namespace NavierStokes.LinearWaveResidual

open HarmonicCalculus Set Filter
open scoped Topology ContDiff BigOperators


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def timeDirection (ε : ℝ) (Vf Vs : E → E) (x : E) : E :=
  Vf x - ε • Vs x

attribute [local simp] real_smul

theorem along_timeDirection ε Vf Vs f (x : E) :
    along (timeDirection ε Vf Vs) f x = along Vf f x - (ε : ℂ) * along Vs f x := by
  simp [along, timeDirection, map_sub, map_smul]

theorem along_mul_real V {f g : E → ℝ} {x}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along V (fun y => f y * g y) x = along V f x * g x + f x * along V g x := by
  simp [along, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

/-- The real base components, with angular velocity `V=R F`. -/
noncomputable def base (R b F G : E → ℝ) (x : E) : Fin 3 → ℝ :=
  ![b x, R x * F x, G x]

noncomputable def complexBase (R b F G : E → ℝ) (x : E) : ComplexVector :=
  fun i => (base R b F G x i : ℂ)

/-- Cylindrical bilinear advection, including the derivative of the frame. -/
noncomputable def transport (R : E → ℝ) (Vr Vθ Vz : E → E)
    (u v : E → ComplexVector) (x : E) : ComplexVector := fun i =>
  u x 0 * along Vr (v · i) x +
    (u x 1 / (R x : ℂ)) * (along Vθ (v · i) x + angularGenerator (v x) i) +
    u x 2 * along Vz (v · i) x

noncomputable def gradient (R : E → ℝ) (Vr Vθ Vz : E → E)
    (p : E → ℂ) (x : E) : ComplexVector :=
  ![along Vr p x, (R x)⁻¹ • along Vθ p x, along Vz p x]

/-- The genuine differential linearization with viscosity `ε`. -/
noncomputable def linearResidual (ε : ℝ) (R : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (B a : E → ComplexVector) (p : E → ℂ) (x : E) : ComplexVector := fun i =>
  along Vt (a · i) x + transport R Vr Vθ Vz B a x i +
    transport R Vr Vθ Vz a B x i + gradient R Vr Vθ Vz p x i -
    (ε : ℂ) * cylindricalVectorLaplacian R Vr Vθ Vz a x i

/-- Matrix `K` from (27), with its radial coefficients actually differentiated. -/
noncomputable def shear (R F G : E → ℝ) (Vr : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector :=
  ![-2 * (F x : ℂ) * a x 1,
    ofReal (2 * F x + R x * along Vr F x) * a x 0,
    ofReal (along Vr G x) * a x 0]

/-- The base derivative and radial-flow connection terms outside `K`. -/
noncomputable def baseDerivativeRemainder (R b F G : E → ℝ) (Vr Vz : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector := fun i =>
  (![a x 0 * ofReal (along Vr b x), (b x : ℂ) / (R x : ℂ) * a x 1, 0] i) +
    a x 2 * ofReal (along Vz (base R b F G · i) x)

noncomputable def materialPhaseDefect (_R b F G : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (Φ : E → ℝ) (x : E) : ℝ :=
  along Vt Φ x + b x * along Vr Φ x + F x * along Vθ Φ x + G x * along Vz Φ x

noncomputable def slowTransport (ε : ℝ) (b G : E → ℝ) (Vs Vr Vz : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector := fun i =>
  -(ε : ℂ) * along Vs (a · i) x +
    (b x : ℂ) * along Vr (a · i) x +
    (G x : ℂ) * along Vz (a · i) x

noncomputable def strippedPressureGradient (Vr Vz : E → E) (p : E → ℂ)
    (x : E) : ComplexVector := ![along Vr p x, 0, along Vz p x]

/-- The complete viscous braces in (31), after removal of phase-square damping. -/
noncomputable def viscousRemainder (R : E → ℝ) (Vr Vθ Vz : E → E) (κ : ℝ)
    (Φ : E → ℝ) (a : E → ComplexVector) (x : E) : ComplexVector := fun i =>
  along Vr (along Vr (a · i)) x + (R x)⁻¹ • along Vr (a · i) x +
    along Vz (along Vz (a · i)) x +
    ((R x) ^ 2)⁻¹ • angularGenerator (angularGenerator (a x)) i +
    2 * phaseFactor κ *
      (ofReal (phaseNormal R Vr Vθ Vz Φ x 0) * along Vr (a · i) x +
        ofReal (phaseNormal R Vr Vθ Vz Φ x 2) * along Vz (a · i) x) +
    phaseFactor κ * ofReal
      (along Vr (phaseNormal R Vr Vθ Vz Φ · 0) x +
        phaseNormal R Vr Vθ Vz Φ x 0 / R x +
        along Vz (phaseNormal R Vr Vθ Vz Φ · 2) x) * a x i +
    2 * phaseFactor κ * ofReal (phaseNormal R Vr Vθ Vz Φ x 1 / R x) *
      angularGenerator (a x) i

noncomputable def principal (ε κ : ℝ) (R F G : E → ℝ) (Vr Vθ Vz Vf : E → E)
    (Φ : E → ℝ) (a : E → ComplexVector) (p : E → ℂ) (x : E) : ComplexVector := fun i =>
  along Vf (a · i) x + shear R F G Vr a x i +
    ofReal (ε * κ ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2) * a x i +
    phaseFactor κ * ofReal (phaseNormal R Vr Vθ Vz Φ x i) * p x

noncomputable def remainder (ε κ : ℝ) (R b F G : E → ℝ) (Vr Vθ Vz Vf Vs : E → E)
    (Φ : E → ℝ) (a : E → ComplexVector) (p : E → ℂ) (x : E) : ComplexVector := fun i =>
  slowTransport ε b G Vs Vr Vz a x i +
    phaseFactor κ * ofReal
      (materialPhaseDefect R b F G Vr Vθ Vz (timeDirection ε Vf Vs) Φ x) * a x i +
    baseDerivativeRemainder R b F G Vr Vz a x i + strippedPressureGradient Vr Vz p x i -
    (ε : ℂ) * viscousRemainder R Vr Vθ Vz κ Φ a x i

theorem differentiableAt_base {R b F G} {x : E}
    (hR : DifferentiableAt ℝ R x) (hb : DifferentiableAt ℝ b x)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) i :
    DifferentiableAt ℝ (base R b F G · i) x := by
  fin_cases i
  · exact hb
  · exact hR.mul hF
  · exact hG

theorem gradient_mode R Vr Vθ Vz κ
    {Φ} {p} {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) (hp : DifferentiableAt ℝ p x)
    (hpθ : along Vθ p x = 0) :
    gradient R Vr Vθ Vz (mode κ Φ p) x = fun i =>
      (strippedPressureGradient Vr Vz p x i +
        phaseFactor κ * ofReal (phaseNormal R Vr Vθ Vz Φ x i) * p x) * carrier κ Φ x := by
  ext i
  fin_cases i <;>
    simp [gradient, strippedPressureGradient, phaseNormal, along_mode _ κ hΦ hp,
      hpθ]
  all_goals ring

/-- The two linear advection terms produce `K` and exactly the displayed
base-derivative and radial-flow connection terms. -/
theorem linearAdvection_mode R b F G Vr Vθ Vz κ
    {Φ} {a} {x : E}
    (hR : DifferentiableAt ℝ R x) (hb : DifferentiableAt ℝ b x)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (hRx : R x ≠ 0) (hDr : along Vr R x = 1)
    (hBθ : ∀ i, along Vθ (base R b F G · i) x = 0)
    (hΦ : DifferentiableAt ℝ Φ x)
    (ha : ∀ i, DifferentiableAt ℝ (a · i) x)
    (haθ : ∀ i, along Vθ (a · i) x = 0) :
    (fun i => transport R Vr Vθ Vz (complexBase R b F G) (vectorMode κ Φ a) x i +
      transport R Vr Vθ Vz (vectorMode κ Φ a) (complexBase R b F G) x i) = fun i =>
      ((b x : ℂ) * along Vr (a · i) x +
        (G x : ℂ) * along Vz (a · i) x + shear R F G Vr a x i +
        baseDerivativeRemainder R b F G Vr Vz a x i +
        phaseFactor κ * ofReal
          (b x * along Vr Φ x + F x * along Vθ Φ x + G x * along Vz Φ x) * a x i) *
        carrier κ Φ x := by
  have hA (V : E → E) (i : Fin 3) :
      along V (vectorMode κ Φ a · i) x =
        (along V (a · i) x +
          phaseFactor κ * ofReal (along V Φ x) * a x i) * carrier κ Φ x :=
    along_mode V κ hΦ (ha i)
  have along_complexBase (V : E → E) {R b F G : E → ℝ} {x : E}
      (hR : DifferentiableAt ℝ R x) (hb : DifferentiableAt ℝ b x)
      (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (i : Fin 3) :
      along V (complexBase R b F G · i) x =
        ofReal (along V (base R b F G · i) x) := along_ofReal V (differentiableAt_base hR hb hF hG i)
  ext i
  fin_cases i <;>
    simp [transport, hA, (fun V i ↦ along_complexBase V hR hb hF hG i), haθ, hBθ, ofReal_zero,
      zero_add] <;>
    simp [complexBase, base, vectorMode, mode, shear, baseDerivativeRemainder,
      angularGenerator, ofReal_add, (show along Vr (fun y => R y * F y) x = F x + R x * along Vr F x by rw [along_mul_real Vr hR hF, hDr, one_mul])] <;>
    field_simp [(show (R x : ℂ) ≠ 0 by exact_mod_cast hRx)] <;> ring

/-- Full identity (31) for the actual amplitude supplied to the linear
operator. The principal and remainder are both explicitly defined above. -/
theorem linearResidual_mode_split {U} ε κ R b F G
    {Vr Vθ Vz} Vf Vs {Φ} {a}
    {p} {pθ} {x : E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) U)
    (hR : DifferentiableAt ℝ R x) (hb : DifferentiableAt ℝ b x)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (hRx : R x ≠ 0) (hDr : along Vr R x = 1)
    (hBθ : ∀ i, along Vθ (base R b F G · i) x = 0)
    (haθ : ∀ i, EqOn (along Vθ (a · i)) (fun _ => 0) U)
    (hΦθ : EqOn (along Vθ Φ) (fun _ => pθ) U)
    (hp : DifferentiableAt ℝ p x) (hpθ : along Vθ p x = 0) (hx : x ∈ U) :
    linearResidual ε R Vr Vθ Vz (timeDirection ε Vf Vs) (complexBase R b F G)
      (vectorMode κ Φ a) (mode κ Φ p) x = fun i =>
      (principal ε κ R F G Vr Vθ Vz Vf Φ a p x i +
        remainder ε κ R b F G Vr Vθ Vz Vf Vs Φ a p x i) * carrier κ Φ x := by
  have dΦ := (hΦ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have da i := ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  ext i
  unfold linearResidual
  rw [show along (timeDirection ε Vf Vs) (vectorMode κ Φ a · i) x =
      (along (timeDirection ε Vf Vs) (a · i) x +
        phaseFactor κ * ofReal (along (timeDirection ε Vf Vs) Φ x) * a x i) *
          carrier κ Φ x from along_mode _ κ dΦ (da i)]
  rw [add_assoc _ (transport R Vr Vθ Vz (complexBase R b F G) (vectorMode κ Φ a) x i)
    (transport R Vr Vθ Vz (vectorMode κ Φ a) (complexBase R b F G) x i)]
  rw [(congrFun (linearAdvection_mode R b F G Vr Vθ Vz κ hR hb hF hG hRx hDr hBθ dΦ da
      (haθ · hx)) i), (congrFun ((fun {U : Set E} R
      {Vr Vθ Vz : E → E} κ {Φ : E → ℝ} {a : E → ComplexVector} {pθ : ℝ} {x : E}
      (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
      (hz : ContDiffOn ℝ ∞ Vz U) (hΦ : ContDiffOn ℝ ∞ Φ U)
      (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) U)
      (haθ : ∀ i, EqOn (along Vθ (a · i)) (fun _ => 0) U)
      (hΦθ : EqOn (along Vθ Φ) (fun _ => pθ) U) (hx : x ∈ U) ↦ show cylindricalVectorLaplacian R Vr Vθ Vz (vectorMode κ Φ a) x = fun i =>
        (viscousRemainder R Vr Vθ Vz κ Φ a x i -
          (κ : ℂ) ^ 2 * ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2) * a x i) *
          carrier κ Φ x by
      rw [cylindricalVectorLaplacian_vectorMode R κ hU hr hθ hz hΦ ha hx,
        cylindricalVectorLaplacian_angular_independent R Vr Vθ Vz hU haθ hx,
        cylindricalLaplacian_phase R Vr Vθ Vz hU hΦθ hx]
      ext i
      simp [viscousRemainder, phaseCross, haθ i hx, phaseNormal]
      ring) R κ hU hr hθ hz hΦ ha haθ hΦθ hx) i), (congrFun (gradient_mode R Vr Vθ Vz κ dΦ hp hpθ) i)]
  simp [principal, remainder, slowTransport, materialPhaseDefect, along_timeDirection,
    ofReal_add, ofReal_mul, ofReal_pow]
  ring

/-! ## Actual slot phase and projected pressure -/

/-- Explicit formula for the phase material defect, including the sign of
the slow-time term. No estimate for this term is assumed. -/
theorem materialPhaseDefect_slot_formula ε p pz x₀
    (b F G : PhaseCalculus.Slow → ℝ) q
    (hε : ε ≠ 0) (hR : 0 < q.1.1)
    (hF : DifferentiableAt ℝ F q.1) (hG : DifferentiableAt ℝ G q.1) :
    materialPhaseDefect (fun y => y.1.1)
      (b ·.1) (F ·.1) (G ·.1)
      (fun _ => PhaseCalculus.eR) (fun _ => PhaseCalculus.eTheta)
      (fun _ => ε • PhaseCalculus.eZ)
      (timeDirection ε (fun _ => PhaseCalculus.eV) (fun _ => PhaseCalculus.eT))
      (PhaseCalculus.phase ε p pz x₀ F G) q =
      b q.1 * x₀ - q.2.2 *
        (b q.1 * (p * PhaseCalculus.slowR F q.1 + pz * PhaseCalculus.slowR G q.1) -
          ε * (p * PhaseCalculus.slowT F q.1 + pz * PhaseCalculus.slowT G q.1) +
          ε * G q.1 * (p * PhaseCalculus.slowZ F q.1 + pz * PhaseCalculus.slowZ G q.1)) := by
  rw [(fun (ε p pz x₀ : ℝ) (b F G : PhaseCalculus.Slow → ℝ)
      q (hR : q.1.1 ≠ 0) ↦ show materialPhaseDefect (fun y => y.1.1)
        (b ·.1) (F ·.1) (G ·.1)
        (fun _ => PhaseCalculus.eR) (fun _ => PhaseCalculus.eTheta)
        (fun _ => ε • PhaseCalculus.eZ)
        (timeDirection ε (fun _ => PhaseCalculus.eV) (fun _ => PhaseCalculus.eT))
        (PhaseCalculus.phase ε p pz x₀ F G) q =
        PhaseCalculus.backwardMaterialOp ε b F G (PhaseCalculus.phase ε p pz x₀ F G) q by
      unfold materialPhaseDefect PhaseCalculus.backwardMaterialOp PhaseCalculus.signedMaterialOp
      simp [along, timeDirection, map_sub, map_smul, smul_eq_mul, PhaseCalculus.baseV]
      field_simp [hR] ; ring) ε p pz x₀ b F G q (ne_of_gt hR)]
  exact PhaseCalculus.backwardMaterialOp_phase ε p pz x₀ b F G q hε hR hF hG

/-! ## Real-linear transfer of the complex calculation -/

section LinearMaps

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

theorem along_map (L : F₁ →L[ℝ] F₂) V {f} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    along V (fun y => L (f y)) x = L (along V f x) := by
  have hd := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  dsimp [Function.comp_def] at hd
  unfold along
  rw [hd]
  rfl

theorem along_along_map (L : F₁ →L[ℝ] F₂) {U} {V}
    {f} {x : E} (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U)
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    along V (along V (fun y => L (f y))) x = L (along V (along V f) x) := by
  rw [along_congr hU (show EqOn (along V (fun y => L (f y))) (fun y => L (along V f y)) U by
      intro y hy
      exact along_map L V ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))) hx]
  exact along_map L V
    (((contDiffOn_along hU hV hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))

theorem cylindricalLaplacian_map (L : F₁ →L[ℝ] F₂) {U} R
    {Vr Vθ Vz} {f} {x : E} (hU : IsOpen U)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    cylindricalLaplacian R Vr Vθ Vz (fun y => L (f y)) x =
      L (cylindricalLaplacian R Vr Vθ Vz f x) := by
  simp [cylindricalLaplacian, along_along_map L hU hr hf hx,
    along_along_map L hU hθ hf hx, along_along_map L hU hz hf hx,
    along_map L Vr ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)),
    map_add, map_smul]

end LinearMaps

noncomputable def realLift (a : E → Fin 3 → ℝ) (x : E) : ComplexVector := fun i => (a x i : ℂ)

noncomputable def realAngularGenerator (a : Fin 3 → ℝ) : Fin 3 → ℝ := ![-a 1, a 0, 0]

noncomputable def realTransport (R : E → ℝ) (Vr Vθ Vz : E → E)
    (u v : E → Fin 3 → ℝ) (x : E) : Fin 3 → ℝ := fun i =>
  u x 0 * along Vr (v · i) x +
    (u x 1 / R x) * (along Vθ (v · i) x + realAngularGenerator (v x) i) +
    u x 2 * along Vz (v · i) x

noncomputable def realFrameLaplacian (R : E → ℝ) (Vr Vθ Vz : E → E)
    (a : E → Fin 3 → ℝ) (x : E) : Fin 3 → ℝ := fun i =>
  cylindricalLaplacian R Vr Vθ Vz (a · i) x + ((R x) ^ 2)⁻¹ *
    (2 * realAngularGenerator (fun j => along Vθ (a · j) x) i +
      realAngularGenerator (realAngularGenerator (a x)) i)

/-- Real component form of the same differential linearization. -/
noncomputable def realComponentLinearResidual (ε : ℝ) (R : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (B a : E → Fin 3 → ℝ) (p : E → ℝ) (x : E) : Fin 3 → ℝ := fun i =>
  along Vt (a · i) x + realTransport R Vr Vθ Vz B a x i +
    realTransport R Vr Vθ Vz a B x i +
    (![along Vr p x, (R x)⁻¹ * along Vθ p x, along Vz p x] i) -
    ε * realFrameLaplacian R Vr Vθ Vz a x i

theorem map_ofReal_mul (L : ℂ →L[ℝ] ℝ) (r : ℝ) z :
    L ((r : ℂ) * z) = r * L z := by
  change L (r • z) = _
  rw [map_smul]
  rfl

theorem map_mul_ofReal (L : ℂ →L[ℝ] ℝ) (r : ℝ) z :
    L (z * (r : ℂ)) = L z * r := by
  rw [mul_comm, map_ofReal_mul]
  ring

/-- The complex linearization transfers through any real continuous linear
functional, in particular real and imaginary parts, because its base is real. -/
theorem realMap_linearResidual {U} (L : ℂ →L[ℝ] ℝ) ε R
    {Vr Vθ Vz} Vt {B}
    {a} {p} {x : E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (ha : ∀ i, ContDiffOn ℝ ∞ (a · i) U)
    (hB : ∀ i, DifferentiableAt ℝ (B · i) x)
    (hp : DifferentiableAt ℝ p x) (hx : x ∈ U) :
    (fun i => L (linearResidual ε R Vr Vθ Vz Vt (realLift B) a p x i)) =
      realComponentLinearResidual ε R Vr Vθ Vz Vt B
        (fun y i => L (a y i)) (fun y => L (p y)) x := by
  ext i
  have map_two_mul (L : ℂ →L[ℝ] ℝ) (z : ℂ) : L (2 * z) = 2 * L z := map_ofReal_mul L 2 z
  fin_cases i <;>
    simp [linearResidual, realComponentLinearResidual, transport, realTransport, realLift,
      gradient, cylindricalVectorLaplacian, realFrameLaplacian, angularGenerator,
      realAngularGenerator, (fun V i ↦ (along_map L V ((fun i ↦ (((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))) i))), (fun V i ↦ along_ofReal V (hB i)), (fun i ↦ cylindricalLaplacian_map L R hU hr hθ hz (ha i) hx), along_map L _ hp,
      ← ofReal_div, map_ofReal_mul, map_mul_ofReal, map_add,
      map_sub, map_neg] <;>
    simp only [← ofReal_neg, ← ofReal_add, ← ofReal_pow,
      ← ofReal_inv, map_ofReal_mul, map_mul_ofReal, (fun (L : ℂ →L[ℝ] ℝ) (r : ℝ) z ↦ show L (z / (r : ℂ)) = L z / r by rw [div_eq_mul_inv, ← ofReal_inv, map_mul_ofReal, div_eq_mul_inv]), map_two_mul,
      true_or] <;> ring

/-! ## The actual Cartesian and cylindrical linearizations -/

open ProblemStatement

noncomputable def spaceDirection (i : Fin 3) (_ : SpaceTime) : SpaceTime :=
  (0, coordinateVector i)

noncomputable def physicalTimeDirection (_ : SpaceTime) : SpaceTime := (1, 0)

noncomputable def coordinateRadius (x : SpaceTime) : ℝ := x.2 0

section Slices

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem along_space_slice {f : SpaceTime → W} {t} {q}
    (hf : DifferentiableAt ℝ f (t, q)) i :
    along (spaceDirection i) f (t, q) = CylindricalResidual.dCoord i (fun y => f (t, y)) q := by
  have hd := (hf.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)).fderiv
  dsimp [Function.comp_def] at hd
  unfold along CylindricalResidual.dCoord spaceDirection
  rw [hd]
  rfl

theorem along_time_slice {f : SpaceTime → W} {t} {q}
    (hf : DifferentiableAt ℝ f (t, q)) :
    along physicalTimeDirection f (t, q) = fderiv ℝ (fun s => f (s, q)) t 1 := by
  have hd := (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t q)).fderiv
  dsimp [Function.comp_def] at hd
  unfold along physicalTimeDirection
  rw [hd]
  rfl

theorem along_space_space_slice {U} {f : SpaceTime → W} {t} {q}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : (t, q) ∈ U) i :
    along (spaceDirection i) (along (spaceDirection i) f) (t, q) =
      CylindricalResidual.dCoord i (CylindricalResidual.dCoord i (fun y => f (t, y))) q := by
  rw [along_space_slice (((contDiffOn_along hU (show ContDiffOn ℝ ∞ (spaceDirection i) U from contDiffOn_const) hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  apply CylindricalResidual.dCoord_congr
  filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hx) : {y | (t, y) ∈ U} ∈ 𝓝 q)] with y hy
  exact along_space_slice ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) i

theorem laplacian_space_slice {U} {f : SpaceTime → W} {t} {q}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : (t, q) ∈ U) :
    cylindricalLaplacian coordinateRadius (spaceDirection 0) (spaceDirection 1) (spaceDirection 2)
      f (t, q) = CylindricalResidual.scalarLaplacian (fun y => f (t, y)) q := by
  unfold cylindricalLaplacian CylindricalResidual.scalarLaplacian coordinateRadius
  rw [along_space_space_slice hU hf hx 0, along_space_space_slice hU hf hx 1,
    along_space_space_slice hU hf hx 2,
    along_space_slice ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) 0]

end Slices

end NavierStokes.LinearWaveResidual
