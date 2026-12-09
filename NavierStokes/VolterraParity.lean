module

public import NavierStokes.NilpotentVolterra
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Piecewise

@[expose] public section

/-!
# Symmetric extension and parity for the actual Volterra solution

The negative half is obtained by reflecting the differential equation.
The integral identity is proved for the glued function at and across the
axis; parity will follow from uniqueness, not from the definition of glue.
-/

noncomputable section

namespace NavierStokes.VolterraParity

open Set Filter MeasureTheory
open scoped Topology
open VolterraAnalyticBounds
open NilpotentVolterra (equationRHS)

noncomputable def paritySign (i : Fin 6) : ℂ := if i.val < 4 then 1 else -1

noncomputable def parityVec : Vec →L[ℂ] Vec :=
  ContinuousLinearMap.pi (fun i => paritySign i • ContinuousLinearMap.proj i)

@[simp] theorem parityVec_apply v i :
    parityVec v i = paritySign i * v i := rfl

@[simp] theorem paritySign_mul_self i : paritySign i * paritySign i = 1 := by grind [paritySign]

@[simp] theorem parityVec_involutive v : parityVec (parityVec v) = v := by grind [parityVec_apply, ← mul_assoc, paritySign_mul_self, one_mul]

def CoefficientParityOn (S : Set ℝ) (U : Set ℂ) (A : Coeff) : Prop :=
  ∀ r ∈ S, ∀ z ∈ U, ∀ i j,
    A (-r) z i j = -(paritySign i * paritySign j) * A r z i j

def ForcingParityOn (S : Set ℝ) (U : Set ℂ) (f : Field) : Prop :=
  ∀ r ∈ S, ∀ z ∈ U, ∀ i, f (-r) z i = -(paritySign i) * f r z i

def CoefficientParity (A : Coeff) : Prop :=
  ∀ r z i j, A (-r) z i j = -(paritySign i * paritySign j) * A r z i j

def ForcingParity (f : Field) : Prop :=
  ∀ r z i, f (-r) z i = -(paritySign i) * f r z i

noncomputable def reflectField (W : Field) : Field := fun r z => W (-r) z

noncomputable def reflectCoeff (A : Coeff) : Coeff := fun r z => -A (-r) z

noncomputable def reflectedForcing (f : Field) : Field := fun r z => -f (-r) z

attribute [local simp] reflectField

@[simp] theorem reflectField_twice W : reflectField (reflectField W) = W := by
  funext r z
  simp

@[simp] theorem reflectCoeff_twice A : reflectCoeff (reflectCoeff A) = A := by
  funext r z
  simp [reflectCoeff]

attribute [local simp] reflectedForcing

@[simp] theorem reflectedForcing_twice f :
    reflectedForcing (reflectedForcing f) = f := by
  funext r z
  simp

@[simp] theorem parameterDeriv_reflect W :
    parameterDeriv (reflectField W) = reflectField (parameterDeriv W) := rfl

/-- The actual regular integral equation on a specified radial set. -/
def IntegralEquationOn (S : Set ℝ) (U : Set ℂ) (A₀ A₁ : Coeff) (f W : Field) : Prop :=
  ∀ r ∈ S, ∀ z ∈ U, W r z = radialInverse (equationRHS A₀ A₁ f W) r z

theorem IntegralEquationOn.reflect {S} {U}
    {A₀ A₁} {f W} (h : IntegralEquationOn S U A₀ A₁ f W) :
    IntegralEquationOn {r | -r ∈ S} U (reflectCoeff A₀) (reflectCoeff A₁)
      (reflectedForcing f) (reflectField W) := by
  intro r hr z hz
  rw [(fun (A₀ A₁ : Coeff) (f W : Field) ↦ show radialInverse (equationRHS (reflectCoeff A₀) (reflectCoeff A₁)
        (reflectedForcing f) (reflectField W)) =
          reflectField (radialInverse (equationRHS A₀ A₁ f W)) by
      rw [(fun (A₀ A₁ : Coeff) (f W : Field) ↦ show equationRHS (reflectCoeff A₀) (reflectCoeff A₁) (reflectedForcing f) (reflectField W) =
            reflectedForcing (equationRHS A₀ A₁ f W) by
          funext r z i
          simp [equationRHS, reflectCoeff, matrixAction,
            Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
          ring), (fun F ↦ show radialInverse (reflectedForcing F) = reflectField (radialInverse F) by
          funext r z i
          simp [radialInverse, smul_neg,
            intervalIntegral.integral_neg, mul_neg, neg_smul])])]
  exact h (-r) hr z hz

noncomputable def glue (Wp Wm : Field) : Field :=
  fun r z => if 0 ≤ r then Wp r z else Wm (-r) z

theorem glue_nonneg Wp Wm {r} (hr : 0 ≤ r) z :
    glue Wp Wm r z = Wp r z := by simp [glue, hr]

theorem glue_nonpos {Wp Wm} (h0 : ∀ z, Wp 0 z = Wm 0 z)
    {r} (hr : r ≤ 0) z : glue Wp Wm r z = Wm (-r) z := by grind [glue, not_le, lt_of_le_of_ne]

theorem equationRHS_congr_at {A₀ A₁} {f W V} {r}
    (h : ∀ z, W r z = V r z) z :
    equationRHS A₀ A₁ f W r z = equationRHS A₀ A₁ f V r z := by
  simp [equationRHS, matrixAction]
  rw [h z, (show parameterDeriv W r z = parameterDeriv V r z by
      funext i
      apply congrArg (fun g => deriv g z)
      funext w
      exact congrFun (h w) i)]

theorem radialInverse_congr_at {F G} {r} {z}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, F (t * r) z = G (t * r) z) :
    radialInverse F r z = radialInverse G r z := by
  funext i
  unfold radialInverse
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change t ^ exponent i • F (t * r) z i = t ^ exponent i • G (t * r) z i
  rw [congrFun (h t (by simpa [uIcc_of_le zero_le_one] using ht)) i]

/-- The symmetric regular integral solution, before the radial smoothness
bootstrap. No differentiability at the glued axis is assumed. -/
structure IsSymmetricIntegralSolution (R : ℝ) (U : Set ℂ)
    (A₀ A₁ : Coeff) (f W : Field) : Prop where
  jointly_continuous : ContinuousOn (fun p => W p.1 p.2) (Icc (-R) R ×ˢ U)
  parameter_holomorphic : ∀ r ∈ Icc (-R) R, ∀ i,
    DifferentiableOn ℂ (W r · i) U
  integral_equation : IntegralEquationOn (Icc (-R) R) U A₀ A₁ f W
  axis_zero : ∀ z ∈ U, W 0 z = 0

abbrev SymmetricPath (R : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (-R) R, E)
abbrev SymmetricCoefficientPath (R : ℝ) := SymmetricPath R (Vec →L[ℂ] Vec)

noncomputable def positiveEmbedding {R : ℝ} (hR : 0 ≤ R) :
    C(Icc (0 : ℝ) R, Icc (-R) R) :=
  ⟨fun x => ⟨x.1, ⟨(neg_nonpos.2 hR).trans x.2.1, x.2.2⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

noncomputable def negativeEmbedding {R : ℝ} (hR : 0 ≤ R) :
    C(Icc (0 : ℝ) R, Icc (-R) R) :=
  ⟨fun x => ⟨-x.1, ⟨neg_le_neg x.2.2, (neg_nonpos.2 x.2.1).trans hR⟩⟩,
    continuous_subtype_val.neg.subtype_mk _⟩

noncomputable def sideEmbedding {R : ℝ} (hR : 0 ≤ R) (b : Bool) :
    C(Icc (0 : ℝ) R, Icc (-R) R) :=
  if b then negativeEmbedding hR else positiveEmbedding hR

noncomputable def sideRestriction {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R) (b : Bool) :
    SymmetricPath R E →L[ℂ] C(Icc (0 : ℝ) R, E) :=
  LinearMap.mkContinuous {
    toFun := fun f => f.comp (sideEmbedding hR b)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  } 1 (by
    intro f
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
    intro x
    exact f.norm_coe_le_norm _)

noncomputable def signedRestriction {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R) (b : Bool) :
    SymmetricPath R E →L[ℂ] C(Icc (0 : ℝ) R, E) :=
  (if b then (-1 : ℂ) else 1) • sideRestriction hR b

noncomputable def sideData {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R) (b : Bool)
    (F : ℂ → SymmetricPath R E) : ℂ → C(Icc (0 : ℝ) R, E) :=
  fun z => signedRestriction hR b (F z)

@[simp] theorem sideData_false {R} {E}
    [NormedAddCommGroup E] [NormedSpace ℂ E] hR
    (F : ℂ → SymmetricPath R E) z x :
    sideData hR false F z x = F z (positiveEmbedding hR x) := by
  simp [sideData, signedRestriction, sideRestriction, sideEmbedding]

@[simp] theorem sideData_true {R} {E}
    [NormedAddCommGroup E] [NormedSpace ℂ E] hR
    (F : ℂ → SymmetricPath R E) z x :
    sideData hR true F z x = -F z (negativeEmbedding hR x) := by
  simp [sideData, signedRestriction, sideRestriction, sideEmbedding]

theorem sideData_holomorphic {R} {E}
    [NormedAddCommGroup E] [NormedSpace ℂ E] hR b
    {F : ℂ → SymmetricPath R E} {U} (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (sideData hR b F) U := (signedRestriction (E := E) hR b).differentiable.comp_differentiableOn hF

noncomputable def symmetricRawField {R : ℝ} (hR : 0 ≤ R)
    (F : ℂ → SymmetricPath R Vec) : Field :=
  fun r z => F z (projIcc (-R) R (by linarith) r)

noncomputable def symmetricRawCoefficient {R : ℝ} (hR : 0 ≤ R)
    (A : ℂ → SymmetricCoefficientPath R) : Coeff :=
  fun r z => LinearMap.toMatrix' (A z (projIcc (-R) R (by linarith) r)).toLinearMap

theorem sideRawField_pos {R} hR
    (F : ℂ → SymmetricPath R Vec) {r} (hr : r ∈ Icc 0 R) z :
    NilpotentVolterra.rawField hR (sideData hR false F) r z =
      symmetricRawField hR F r z := by
  simp [NilpotentVolterra.rawField, NilpotentVolterra.extendPath, sideData_false,
    symmetricRawField]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨(neg_nonpos.2 hR).trans hr.1, hr.2⟩]
  rfl

theorem sideRawField_neg {R} hR
    (F : ℂ → SymmetricPath R Vec) {r} (hr : r ∈ Icc 0 R) z :
    NilpotentVolterra.rawField hR (sideData hR true F) r z =
      reflectedForcing (symmetricRawField hR F) r z := by
  simp [NilpotentVolterra.rawField, NilpotentVolterra.extendPath, sideData_true,
    symmetricRawField, reflectedForcing]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨neg_le_neg hr.2, (neg_nonpos.2 hr.1).trans hR⟩]
  rfl

theorem sideRawCoefficient_pos {R} hR
    (A : ℂ → SymmetricCoefficientPath R) {r} (hr : r ∈ Icc 0 R) z :
    NilpotentVolterra.rawCoefficient hR (sideData hR false A) r z =
      symmetricRawCoefficient hR A r z := by
  simp [NilpotentVolterra.rawCoefficient, sideData_false, symmetricRawCoefficient]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨(neg_nonpos.2 hR).trans hr.1, hr.2⟩]
  rfl

theorem sideRawCoefficient_neg {R} hR
    (A : ℂ → SymmetricCoefficientPath R) {r} (hr : r ∈ Icc 0 R) z :
    NilpotentVolterra.rawCoefficient hR (sideData hR true A) r z =
      reflectCoeff (symmetricRawCoefficient hR A) r z := by
  simp [NilpotentVolterra.rawCoefficient, sideData_true, symmetricRawCoefficient,
    reflectCoeff]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨neg_le_neg hr.2, (neg_nonpos.2 hr.1).trans hR⟩]
  ext i j
  rfl

theorem side_shape {R} hR
    {A : ℂ → SymmetricCoefficientPath R}
    (hA : DerivativeShape (symmetricRawCoefficient hR A)) b :
    DerivativeShape (NilpotentVolterra.rawCoefficient hR (sideData hR b A)) := by
  intro r z i j hij
  let s := projIcc 0 R hR r
  rw [(show NilpotentVolterra.rawCoefficient hR (sideData hR b A) r z =
      NilpotentVolterra.rawCoefficient hR (sideData hR b A) s z by simp [NilpotentVolterra.rawCoefficient, s, projIcc_val])]
  cases b with
  | false => rw [sideRawCoefficient_pos hR A s.2 z]; exact hA s z i j hij
  | true =>
      rw [sideRawCoefficient_neg hR A s.2 z]
      change -symmetricRawCoefficient hR A (-s) z i j = 0
      rw [hA (-s) z i j hij, neg_zero]

/-- The positive solver's lifted function satisfies the normalized integral
equation, including its value at zero. -/
theorem lifted_integralEquation {R} hR
    {A₀ A₁}
    {f W : ℂ → NilpotentVolterra.Path R} {U}
    (hU : IsOpen U) (hWholo : DifferentiableOn ℂ W U)
    (hW : ∀ z ∈ U, W z = NilpotentVolterra.pathInverse hR exponent
      (NilpotentVolterra.rhsPath A₀ A₁ f W z)) :
    IntegralEquationOn (Icc 0 R) U (NilpotentVolterra.rawCoefficient hR A₀)
      (NilpotentVolterra.rawCoefficient hR A₁) (NilpotentVolterra.rawField hR f)
      (NilpotentVolterra.liftedField hR A₀ A₁ f W) := by
  intro r hr z hz
  change radialInverse (fun s z => NilpotentVolterra.extendPath hR
    (NilpotentVolterra.rhsPath A₀ A₁ f W z) s) r z = _
  apply radialInverse_congr_at
  intro t ht
  exact NilpotentVolterra.liftedField_rhs hR A₀ A₁ f W hU hWholo hW
    (NilpotentVolterra.scaled_radius_mem hr ht) hz

theorem positive_equation_change_data {R} {U}
    {A₀ A₁ B₀ B₁} {f g W}
    (h : IntegralEquationOn (Icc 0 R) U A₀ A₁ f W)
    (h₀ : ∀ r ∈ Icc 0 R, ∀ z ∈ U, A₀ r z = B₀ r z)
    (h₁ : ∀ r ∈ Icc 0 R, ∀ z ∈ U, A₁ r z = B₁ r z)
    (hf : ∀ r ∈ Icc 0 R, ∀ z ∈ U, f r z = g r z) :
    IntegralEquationOn (Icc 0 R) U B₀ B₁ g W := by
  intro r hr z hz
  rw [h r hr z hz]
  apply radialInverse_congr_at
  intro t ht
  have htr := NilpotentVolterra.scaled_radius_mem hr ht
  simp [equationRHS, matrixAction, h₀ _ htr _ hz, h₁ _ htr _ hz, hf _ htr _ hz]

noncomputable def sideSolution {R : ℝ} (hR : 0 ≤ R) (b : Bool)
    (A₀ A₁ : ℂ → SymmetricCoefficientPath R) (f : ℂ → SymmetricPath R Vec) : Field :=
  NilpotentVolterra.liftedField hR (sideData hR b A₀) (sideData hR b A₁) (sideData hR b f)
    (NilpotentVolterra.integralSolution hR
      (sideData hR b A₀) (sideData hR b A₁) (sideData hR b f))

/-- Two independently solved half-intervals are glued at their common zero
axis trace. No parity of the output occurs in this definition. -/
noncomputable def symmetricSolution {R : ℝ} (hR : 0 ≤ R)
    (A₀ A₁ : ℂ → SymmetricCoefficientPath R) (f : ℂ → SymmetricPath R Vec) : Field :=
  glue (sideSolution hR false A₀ A₁ f) (sideSolution hR true A₀ A₁ f)

theorem sideSolution_spec {R} hR b
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {U} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁)) :
    NilpotentVolterra.IsRegularSolution R U
      (NilpotentVolterra.rawCoefficient hR (sideData hR b A₀))
      (NilpotentVolterra.rawCoefficient hR (sideData hR b A₁))
      (NilpotentVolterra.rawField hR (sideData hR b f)) (sideSolution hR b A₀ A₁ f) ∧
    IntegralEquationOn (Icc 0 R) U
      (NilpotentVolterra.rawCoefficient hR (sideData hR b A₀))
      (NilpotentVolterra.rawCoefficient hR (sideData hR b A₁))
      (NilpotentVolterra.rawField hR (sideData hR b f)) (sideSolution hR b A₀ A₁ f) ∧
    ∀ z, sideSolution hR b A₀ A₁ f 0 z = 0 := by
  obtain ⟨hA, heq⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR b hA₀) (sideData_holomorphic hR b hA₁)
    (sideData_holomorphic hR b hf) (side_shape hR hshape b)
  exact ⟨NilpotentVolterra.liftedField_isRegularSolution hR _ _ _ _ hU hA heq,
    lifted_integralEquation hR hU hA heq,
    NilpotentVolterra.liftedField_axis_zero hR _ _ _ _⟩

/-- Actual existence on a symmetric radial interval. Only holomorphy in
the parameter and continuity in the radial coordinate are used here. -/
theorem symmetricSolution_spec {R} hR
    {A₀ A₁} {f : ℂ → SymmetricPath R Vec}
    {U} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁)) :
    IsSymmetricIntegralSolution R U (symmetricRawCoefficient hR A₀)
      (symmetricRawCoefficient hR A₁) (symmetricRawField hR f)
      (symmetricSolution hR A₀ A₁ f) := by
  obtain ⟨hp, hE, hA⟩ := sideSolution_spec hR false hU hA₀ hA₁ hf hshape
  obtain ⟨hm, hD, hC⟩ := sideSolution_spec hR true hU hA₀ hA₁ hf hshape
  have hB : ∀ z, sideSolution hR false A₀ A₁ f 0 z =
      sideSolution hR true A₀ A₁ f 0 z := by
    intro z
    rw [hA z, hC z]
  exact {
    jointly_continuous := (fun {R : ℝ} {U : Set ℂ} {Wp Wm : Field}
      (h0 : ∀ z ∈ U, Wp 0 z = Wm 0 z)
      (hp : ContinuousOn (fun p : ℝ × ℂ => Wp p.1 p.2) (Icc 0 R ×ˢ U))
      (hm : ContinuousOn (fun p : ℝ × ℂ => Wm p.1 p.2) (Icc 0 R ×ˢ U)) ↦ show ContinuousOn (fun p => glue Wp Wm p.1 p.2) (Icc (-R) R ×ˢ U) by
        apply ContinuousOn.if
        · intro p h
          have he : (0 : ℝ) = p.1 :=
            frontier_le_subset_eq continuous_const continuous_fst h.2
          simpa [← he, neg_zero] using h0 p.2 h.1.2
        · apply hp.mono
          intro p h
          exact ⟨⟨(show 0 ≤ p.1 by simpa [(isClosed_le continuous_const continuous_fst).closure_eq, mem_ofPred_eq] using h.2), h.1.1.2⟩, h.1.2⟩
        · apply hm.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
          intro p h
          exact ⟨⟨neg_nonneg.2 (closure_lt_subset_le continuous_fst continuous_const
              (show p ∈ closure {p | p.1 < 0} by simpa [not_le] using h.2) : p.1 ≤ 0), show -p.1 ≤ R by linarith [h.1.1.1]⟩, h.1.2⟩) (fun z _ => hB z)
      hp.jointly_continuous hm.jointly_continuous
    parameter_holomorphic := fun _ hr i => (fun {R : ℝ} {U : Set ℂ} {Wp Wm : Field}
      (hp : ∀ r ∈ Icc 0 R, ∀ i, DifferentiableOn ℂ (Wp r · i) U)
      (hm : ∀ r ∈ Icc 0 R, ∀ i, DifferentiableOn ℂ (Wm r · i) U)
      {r : ℝ} (hr : r ∈ Icc (-R) R) i ↦ show DifferentiableOn ℂ (glue Wp Wm r · i) U by
        by_cases hs : 0 ≤ r
        · simpa [glue, hs] using hp r ⟨hs, hr.2⟩ i
        · have hn : -r ∈ Icc 0 R := ⟨neg_nonneg.2 (le_of_not_ge hs), by linarith [hr.1]⟩
          simpa [glue, hs] using hm (-r) hn i)
      hp.parameter_holomorphic hm.parameter_holomorphic hr i
    integral_equation := (fun {R : ℝ} {U : Set ℂ} {A₀ A₁ : Coeff}
      {f Wp Wm : Field} (h0 : ∀ z, Wp 0 z = Wm 0 z)
      (hp : IntegralEquationOn (Icc 0 R) U A₀ A₁ f Wp)
      (hm : IntegralEquationOn (Icc 0 R) U (reflectCoeff A₀) (reflectCoeff A₁)
        (reflectedForcing f) Wm) ↦ show IntegralEquationOn (Icc (-R) R) U A₀ A₁ f (glue Wp Wm) by
        intro r hr z hz
        by_cases hs : 0 ≤ r
        · rw [glue_nonneg Wp Wm hs, hp r ⟨hs, hr.2⟩ z hz]
          apply radialInverse_congr_at
          intro t ht
          exact (equationRHS_congr_at (glue_nonneg Wp Wm (mul_nonneg ht.1 hs) ·) z).symm
        · have hs' : r ≤ 0 := le_of_not_ge hs
          have he := (fun {R : ℝ} {U : Set ℂ} {A₀ A₁ : Coeff} {f W : Field}
            (h : IntegralEquationOn (Icc 0 R) U (reflectCoeff A₀) (reflectCoeff A₁)
              (reflectedForcing f) W) ↦ show IntegralEquationOn (Icc (-R) 0) U A₀ A₁ f (reflectField W) by
              intro r hr z hz
              simpa using (h.reflect r ⟨neg_nonneg.2 hr.2, by linarith [hr.1]⟩ z hz)) hm r ⟨hr.1, hs'⟩ z hz
          change Wm (-r) z = _ at he
          rw [glue_nonpos h0 hs', he]
          apply radialInverse_congr_at
          intro t ht
          exact (equationRHS_congr_at
            (glue_nonpos h0 (mul_nonpos_of_nonneg_of_nonpos ht.1 hs') ·) z).symm) hB (positive_equation_change_data hE
                (fun r hr z _ => sideRawCoefficient_pos hR A₀ hr z)
                (fun r hr z _ => sideRawCoefficient_pos hR A₁ hr z)
                (fun r hr z _ => sideRawField_pos hR f hr z) : IntegralEquationOn (Icc 0 R) U (symmetricRawCoefficient hR A₀)
      (symmetricRawCoefficient hR A₁) (symmetricRawField hR f)
      (sideSolution hR false A₀ A₁ f)) (positive_equation_change_data hD
                (fun r hr z _ => sideRawCoefficient_neg hR A₀ hr z)
                (fun r hr z _ => sideRawCoefficient_neg hR A₁ hr z)
                (fun r hr z _ => sideRawField_neg hR f hr z) : IntegralEquationOn (Icc 0 R) U (reflectCoeff (symmetricRawCoefficient hR A₀))
      (reflectCoeff (symmetricRawCoefficient hR A₁)) (reflectedForcing (symmetricRawField hR f))
      (sideSolution hR true A₀ A₁ f))
    axis_zero := fun z _ => (glue_nonneg _ _ le_rfl z).trans (hA z) }

theorem reflected_matrix_parity {S} {U} {A}
    (hA : CoefficientParityOn S U A) {r} (hr : r ∈ S)
    {z} (hz : z ∈ U) v :
    (reflectCoeff A r z).mulVec (parityVec v) = parityVec ((A r z).mulVec v) := by
  funext i
  simp [Matrix.mulVec, dotProduct, parityVec_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (-A (-r) z i j) * (paritySign j * v j) = paritySign i * (A r z i j * v j)
  rw [hA r hr z hz i j]
  calc
    _ = paritySign i * A r z i j * (paritySign j * paritySign j) * v j := by ring
    _ = _ := by rw [paritySign_mul_self]; ring

theorem reflected_forcing_parity {S} {U} {f}
    (hf : ForcingParityOn S U f) {r} (hr : r ∈ S) {z} (hz : z ∈ U) :
    reflectedForcing f r z = parityVec (f r z) := by
  funext i
  change -f (-r) z i = paritySign i * f r z i
  rw [hf r hr z hz i]
  ring

noncomputable def parityPath (R : ℝ) :
    NilpotentVolterra.Path R →L[ℂ] NilpotentVolterra.Path R :=
  ContinuousLinearMap.compLeftContinuous ℂ (Icc (0 : ℝ) R) parityVec

@[simp] theorem parityPath_apply {R} W
    r : parityPath R W r = parityVec (W r) := rfl

@[simp] theorem parityPath_involutive {R} W :
    parityPath R (parityPath R W) = W := by
  ext r i
  exact congrFun (parityVec_involutive (W r)) i

theorem parityPath_deriv {R} {W} {z : ℂ}
    (hW : DifferentiableAt ℂ W z) :
    deriv (fun w => parityPath R (W w)) z = parityPath R (deriv W z) :=
  ((parityPath R).hasFDerivAt.comp_hasDerivAt z hW.hasDerivAt).deriv

theorem sideData_coefficient_parity {R} hR
    {A} {U}
    (hA : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A))
    {z} (hz : z ∈ U) (r : Icc (0 : ℝ) R) v :
    sideData hR true A z r (parityVec v) = parityVec (sideData hR false A z r v) := by
  have hh := reflected_matrix_parity hA r.2 hz v
  rw [← sideRawCoefficient_neg hR A r.2 z, ← sideRawCoefficient_pos hR A r.2 z] at hh
  simpa [NilpotentVolterra.rawCoefficient_mulVec, projIcc_val] using hh

/-- Parity transforms a solution of the positive equation into a solution
of the reflected positive equation. -/
theorem parity_transforms_equation {R} hR
    {A₀ A₁} {f}
    {W} {U} (hU : IsOpen U)
    (hW : DifferentiableOn ℂ W U)
    (hA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    (heq : ∀ z ∈ U, W z = NilpotentVolterra.pathInverse hR exponent
      (NilpotentVolterra.rhsPath (sideData hR false A₀) (sideData hR false A₁)
        (sideData hR false f) W z)) :
    ∀ z ∈ U, parityPath R (W z) = NilpotentVolterra.pathInverse hR exponent
      (NilpotentVolterra.rhsPath (sideData hR true A₀) (sideData hR true A₁)
        (sideData hR true f) (fun w => parityPath R (W w)) z) := by
  intro z hz
  rw [(fun {R : ℝ} hR
      {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
      {W : ℂ → NilpotentVolterra.Path R} {U : Set ℂ}
      (hA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
      (hA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
      (hf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
      {z : ℂ} (hz : z ∈ U) (hW : DifferentiableAt ℂ W z) ↦ show NilpotentVolterra.rhsPath (sideData hR true A₀) (sideData hR true A₁)
        (sideData hR true f) (fun w => parityPath R (W w)) z =
      parityPath R (NilpotentVolterra.rhsPath (sideData hR false A₀)
        (sideData hR false A₁) (sideData hR false f) W z) by
      unfold NilpotentVolterra.rhsPath
      rw [parityPath_deriv hW]
      ext r i
      change (sideData hR true f z r + ((sideData hR true A₀ z r) (parityVec (W z r)) +
        (sideData hR true A₁ z r) (parityVec (deriv W z r)))) i =
        (parityVec (sideData hR false f z r +
          ((sideData hR false A₀ z r) (W z r) +
            (sideData hR false A₁ z r) (deriv W z r)))) i
      rw [(fun {R : ℝ} hR
          {f : ℂ → SymmetricPath R Vec} {U : Set ℂ}
          (hf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
          {z : ℂ} (hz : z ∈ U) r ↦ show sideData hR true f z r = parityVec (sideData hR false f z r) by
          have hh := reflected_forcing_parity hf r.2 hz
          rw [← sideRawField_neg hR f r.2 z, ← sideRawField_pos hR f r.2 z] at hh
          simpa [NilpotentVolterra.rawField, NilpotentVolterra.extendPath, projIcc_val] using hh) hR hf hz r,
        sideData_coefficient_parity hR hA₀ hz r,
        sideData_coefficient_parity hR hA₁ hz r, map_add, map_add]) hR hA₀ hA₁ hf hz (hW.differentiableAt (hU.mem_nhds hz)),
    heq z hz, (fun {R : ℝ} hR W ↦ show parityPath R (NilpotentVolterra.pathInverse hR exponent W) =
        NilpotentVolterra.pathInverse hR exponent (parityPath R W) by
        ext r i
        change paritySign i • ((r : ℝ) • (∫ t in (0 : ℝ)..1,
            (t ^ exponent i) • NilpotentVolterra.extendPath hR W (t * r) i)) =
          (r : ℝ) • (∫ t in (0 : ℝ)..1,
            (t ^ exponent i) • (paritySign i • NilpotentVolterra.extendPath hR W (t * r) i))
        rw [smul_comm (paritySign i), ← intervalIntegral.integral_smul]
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        exact smul_comm _ _ _)]

/-- The half-interval solutions have the required relation by uniqueness
of the genuine integral equation. -/
theorem side_curves_parity {R} hR
    {A₀ A₁} {f}
    {U} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁))
    (hpA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hpA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hpf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f)) :
    EqOn
      (NilpotentVolterra.integralSolution hR (sideData hR true A₀)
        (sideData hR true A₁) (sideData hR true f))
      (fun z => parityPath R (NilpotentVolterra.integralSolution hR
        (sideData hR false A₀) (sideData hR false A₁) (sideData hR false f) z)) U := by
  obtain ⟨hp, hB⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR false hA₀) (sideData_holomorphic hR false hA₁)
    (sideData_holomorphic hR false hf) (side_shape hR hshape false)
  obtain ⟨hm, hA⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR true hA₀) (sideData_holomorphic hR true hA₁)
    (sideData_holomorphic hR true hf) (side_shape hR hshape true)
  exact NilpotentVolterra.integral_solution_unique hR hU
    (sideData_holomorphic hR true hA₀) (sideData_holomorphic hR true hA₁)
    hm ((parityPath R).differentiable.comp_differentiableOn hp)
    (side_shape hR hshape true) hA
    (parity_transforms_equation hR hU hp hpA₀ hpA₁ hpf hB)

theorem sideSolution_parity {R} hR
    {A₀ A₁} {f : ℂ → SymmetricPath R Vec}
    {U} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁))
    (hpA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hpA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hpf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    {r} (hr : r ∈ Icc 0 R) {z} (hz : z ∈ U) :
    sideSolution hR true A₀ A₁ f r z =
      parityVec (sideSolution hR false A₀ A₁ f r z) := by
  obtain ⟨_, hB⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR false hA₀) (sideData_holomorphic hR false hA₁)
    (sideData_holomorphic hR false hf) (side_shape hR hshape false)
  obtain ⟨_, hA⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR true hA₀) (sideData_holomorphic hR true hA₁)
    (sideData_holomorphic hR true hf) (side_shape hR hshape true)
  unfold sideSolution
  rw [NilpotentVolterra.liftedField_eq_trace hR _ _ _ _ (hA z hz) hr,
    NilpotentVolterra.liftedField_eq_trace hR _ _ _ _ (hB z hz) hr]
  exact congrArg (fun V => V (projIcc 0 R hR r))
    (side_curves_parity hR hU hA₀ hA₁ hf hshape hpA₀ hpA₁ hpf hz)

/-- The actual symmetric solution has the prescribed vector parity.
The coefficient/source parity hypotheses are transformed through the
integral equation, and equality follows from holomorphic uniqueness. -/
theorem symmetricSolution_parity {R} hR
    {A₀ A₁} {f : ℂ → SymmetricPath R Vec}
    {U} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁))
    (hpA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hpA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hpf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    {r} (hr : r ∈ Icc (-R) R) {z} (hz : z ∈ U) :
    symmetricSolution hR A₀ A₁ f (-r) z =
      parityVec (symmetricSolution hR A₀ A₁ f r z) := by
  have hA : ∀ w, sideSolution hR false A₀ A₁ f 0 w =
      sideSolution hR true A₀ A₁ f 0 w := by
    intro w
    exact (NilpotentVolterra.liftedField_axis_zero hR _ _ _ _ w).trans
      (NilpotentVolterra.liftedField_axis_zero hR _ _ _ _ w).symm
  unfold symmetricSolution
  by_cases hs : 0 ≤ r
  · grind [glue_nonpos hA (neg_nonpos.2 hs), neg_neg, glue_nonneg _ _ hs, glue_nonpos, neg_nonpos, glue_nonneg, sideSolution_parity]
  · have hs' : r ≤ 0 := le_of_not_ge hs
    have hn : -r ∈ Icc 0 R := ⟨neg_nonneg.2 hs', by linarith [hr.1]⟩
    rw [glue_nonneg _ _ hn.1, glue_nonpos hA hs',
      sideSolution_parity hR hU hA₀ hA₁ hf hshape hpA₀ hpA₁ hpf hn hz,
      parityVec_involutive]

/-- This is the component form used by the smooth even-descent theorem. -/
theorem first_components_even {W : Field} {R} {U : Set ℂ}
    (hW : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, W (-r) z = parityVec (W r z))
    i (hi : i.val < 4) {z} (hz : z ∈ U) :
    ∀ r ∈ Ioo (-R) R, W (-r) z i = W r z i := by
  intro r hr
  simpa [parityVec_apply, paritySign, hi] using congrFun (hW r ⟨hr.1.le, hr.2.le⟩ z hz) i

end NavierStokes.VolterraParity
