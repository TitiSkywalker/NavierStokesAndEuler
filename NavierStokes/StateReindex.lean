module

public import NavierStokes.ParticularWaveBounds
public import NavierStokes.HarmonicResidual
public import NavierStokes.LiftedMeanResidual
public import Aesop.BuiltinRules
public import Init.ByCases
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
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Isometric reindexing of the actual correction state

Pullback along `e : D ≃ₗᵢ[ℝ] E` sends fields on `E` to fields on `D`.
Vector directions are transported by `e.symm`.  The final specialization is
the existing associator from `PressureStream.Lift S` to `((ℝ × S) × Plane)`.
-/

noncomputable section

namespace NavierStokes.StateReindex

open Set Filter Function HarmonicCalculus
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def cylinder (e : D ≃ₗᵢ[ℝ] E) : (D × ℝ) ≃ₗᵢ[ℝ] (E × ℝ) where
  toLinearEquiv := e.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  norm_map' x := by
    change max ‖e x.1‖ ‖x.2‖ = max ‖x.1‖ ‖x.2‖
    rw [e.norm_map]

@[simp] theorem cylinder_apply (e : D ≃ₗᵢ[ℝ] E) x :
    cylinder e x = (e x.1, x.2) := rfl

@[simp] theorem cylinder_symm_apply (e : D ≃ₗᵢ[ℝ] E) x :
    (cylinder e).symm x = (e.symm x.1, x.2) := rfl

noncomputable def vector (e : D ≃ₗᵢ[ℝ] E) (V : E → E) : D → D :=
  ParticularWaveBounds.reindexVector e V

theorem fderiv_pull (e : D ≃ₗᵢ[ℝ] E) (f : E → F) x v :
    fderiv ℝ (fun y => f (e y)) x v = fderiv ℝ f (e x) (e v) := by
  change fderiv ℝ (f ∘ e.toContinuousLinearEquiv) x v = _
  rw [e.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem along_pull (e : D ≃ₗᵢ[ℝ] E) V (f : E → F) :
    along (vector e V) (fun x => f (e x)) = fun x => along V f (e x) := by
  funext x
  unfold along vector ParticularWaveBounds.reindexVector
  rw [fderiv_pull, e.apply_symm_apply]

theorem along_pull_component {ι : Type*} (e : D ≃ₗᵢ[ℝ] E) V
    (f : E → ι → F) i :
    along (vector e V) (fun x => f (e x) i) =
      fun x => along V (f · i) (e x) := along_pull e V (f · i)

theorem norm_iteratedFDeriv_pull (e : D ≃ₗᵢ[ℝ] E) (f : E → F) m x :
    ‖iteratedFDeriv ℝ m (fun y => f (e y)) x‖ = ‖iteratedFDeriv ℝ m f (e x)‖ :=
  e.norm_iteratedFDeriv_comp_right f x m

noncomputable def field (e : D ≃ₗᵢ[ℝ] E) (f : MeanIncrementBounds.Field E) :
    MeanIncrementBounds.Field D := fun n x => f n (e x)

noncomputable def triple (e : D ≃ₗᵢ[ℝ] E) (b : MeanIncrementBounds.Triple E) :
    MeanIncrementBounds.Triple D := ⟨field e b.radial, field e b.angular, field e b.axial⟩

noncomputable def operators (e : D ≃ₗᵢ[ℝ] E) (o : MeanIncrementBounds.Operators E) :
    MeanIncrementBounds.Operators D where
  epsilon := o.epsilon
  radialFrequency := o.radialFrequency
  fastCoefficient := o.fastCoefficient
  radius := fun x => o.radius (e x)
  radialProfile := fun x => o.radialProfile (e x)
  eR := e.symm o.eR
  eZ := e.symm o.eZ
  eT := e.symm o.eT
  vR := e.symm o.vR
  vT := e.symm o.vT

noncomputable def context (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) :
    CorrectionState.Context D where
  operators := operators e c.operators
  base := triple e c.base
  virtualTheta := field e c.virtualTheta
  virtualAxial := field e c.virtualAxial

noncomputable def oscillation (e : D ≃ₗᵢ[ℝ] E) (u : CorrectionState.Oscillation E) :
    CorrectionState.Oscillation D := fun n x => u n (cylinder e x)

noncomputable def errors (e : D ≃ₗᵢ[ℝ] E) (a : CorrectionState.ExcludedErrors E) :
    CorrectionState.ExcludedErrors D :=
  ⟨oscillation e a.base, oscillation e a.gaussian, oscillation e a.aliasError⟩

noncomputable def state (e : D ≃ₗᵢ[ℝ] E) (u : CorrectionState.State E) : CorrectionState.State D where
  mean := triple e u.mean
  pressure := field e u.pressure
  oscillation := oscillation e u.oscillation
  oscillatoryPressure := fun n x => u.oscillatoryPressure n (cylinder e x)
  errors := errors e u.errors

/-! ## Finite harmonic coefficients -/

noncomputable def coefficients (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) :
    HarmonicFields.Coefficients D :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun f : E → ℂ => fun x => f (e x)) rfl a.coeff)

@[simp] theorem coefficients_apply e (a : HarmonicFields.Coefficients E)
    j (x : D) : coefficients e a j x = a j (e x) := rfl

theorem coefficients_support (e : D ≃ₗᵢ[ℝ] E) a :
    (coefficients e a).support = a.support := by
  ext j
  simp [Finsupp.mem_support_iff]
  apply not_congr
  constructor
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact congrFun h x
  · aesop

@[simp] theorem coefficients_zero (e : D ≃ₗᵢ[ℝ] E) : coefficients e 0 = 0 := by
  ext j x
  rfl

theorem coefficients_add (e : D ≃ₗᵢ[ℝ] E) a b :
    coefficients e (a + b) = coefficients e a + coefficients e b := by
  ext j x
  rfl

theorem coefficients_sub (e : D ≃ₗᵢ[ℝ] E) a b :
    coefficients e (a - b) = coefficients e a - coefficients e b := by
  ext j x
  rfl

theorem coefficients_mul (e : D ≃ₗᵢ[ℝ] E) a b :
    coefficients e (a * b) = coefficients e a * coefficients e b := by
  ext j x
  simp [coefficients_apply, HarmonicFields.convolution_apply, coefficients_support]

attribute [local simp] coefficients_apply

theorem coefficients_constant (e : D ≃ₗᵢ[ℝ] E) a :
    coefficients e (HarmonicFields.constantCoefficient a) =
      HarmonicFields.constantCoefficient (fun x => a (e x)) := by
  ext j x
  by_cases hj : j = 0
  · subst j
    simp [HarmonicFields.constantCoefficient]
  · simp [HarmonicFields.constantCoefficient, hj]

theorem harmonicField_pull e a
    k (Phi : E → ℝ) kp (x : D × ℝ) :
    HarmonicFields.field (coefficients e a) k (fun y => Phi (e y)) kp x =
      HarmonicFields.field a k Phi kp (cylinder e x) := (fun x theta ↦ show HarmonicFields.evaluate (coefficients e a) x theta = HarmonicFields.evaluate a (e x) theta by simp [HarmonicFields.evaluate, Finsupp.sum, coefficients_support, coefficients_apply]) x.1 _

theorem bandLimited_pull (e : D ≃ₗᵢ[ℝ] E) {a} {N}
    (ha : HarmonicFields.BandLimited a N) : HarmonicFields.BandLimited (coefficients e a) N := by grind [HarmonicFields.BandLimited, coefficients_support]

theorem differentiate_pull (e : D ≃ₗᵢ[ℝ] E) V k
    Phi a :
    HarmonicFields.differentiate (vector e V) k (fun x => Phi (e x)) (coefficients e a) =
      coefficients e (HarmonicFields.differentiate V k Phi a) := by
  ext j x
  have coefficients_fun (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) (j : ℤ) :
      coefficients e a j = fun x => a j (e x) := rfl
  simp [HarmonicFields.differentiate_apply, coefficients_apply, coefficients_fun,
    HarmonicFields.derivativeCoefficient, along_pull]

theorem angularDifferentiate_pull (e : D ≃ₗᵢ[ℝ] E) kp
    a :
    HarmonicFields.angularDifferentiate kp (coefficients e a) =
      coefficients e (HarmonicFields.angularDifferentiate kp a) := by
  ext j x
  rfl

theorem realCoefficients_pull (e : D ≃ₗᵢ[ℝ] E) a :
    HarmonicResidual.realCoefficients (coefficients e a) =
      coefficients e (HarmonicResidual.realCoefficients a) := by aesop

noncomputable def block (e : D ≃ₗᵢ[ℝ] E) (b : CorrectionState.HarmonicBlock E) :
    CorrectionState.HarmonicBlock D where
  velocity n i := coefficients e (b.velocity n i)
  pressure n := coefficients e (b.pressure n)
  frequency := b.frequency
  phase n x := b.phase n (e x)
  angularFrequency := b.angularFrequency

noncomputable def blockCoefficients (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicResidual.BlockCoefficients E) :
    HarmonicResidual.BlockCoefficients D := fun n i => coefficients e (a n i)

theorem block_oscillation (e : D ≃ₗᵢ[ℝ] E) b :
    (block e b).oscillation = oscillation e b.oscillation := by
  funext n x i
  exact congrArg Complex.re (harmonicField_pull e (b.velocity n i) (b.frequency n)
    (b.phase n) (b.angularFrequency n) x)

theorem block_pressure (e : D ≃ₗᵢ[ℝ] E) b :
    (block e b).oscillatoryPressure = fun n x => b.oscillatoryPressure n (cylinder e x) := by
  funext n x
  exact congrArg Complex.re (harmonicField_pull e (b.pressure n) (b.frequency n)
    (b.phase n) (b.angularFrequency n) x)

/-! ## The actual coefficient residual -/

noncomputable def frame (e : D ≃ₗᵢ[ℝ] E) (g : HarmonicResidual.Frame E) : HarmonicResidual.Frame D where
  radius := fun x => g.radius (e x)
  radial := vector e g.radial
  axial := vector e g.axial
  time := vector e g.time
  viscosity := g.viscosity

theorem rotate_pull (e : D ≃ₗᵢ[ℝ] E) a :
    HarmonicResidual.rotate (fun i => coefficients e (a i)) =
      fun i => coefficients e (HarmonicResidual.rotate a i) := by
  funext i
  fin_cases i <;> simp [HarmonicResidual.rotate, (fun (e : D ≃ₗᵢ[ℝ] E) a ↦ show coefficients e (-a) = -coefficients e a by
      ext j x
      rfl)]

theorem transportCoefficients_pull (e : D ≃ₗᵢ[ℝ] E) g
    k Phi kp a b :
    HarmonicResidual.transport (frame e g) k (fun x => Phi (e x)) kp
      (fun i => coefficients e (a i)) (fun i => coefficients e (b i)) =
      fun i => coefficients e (HarmonicResidual.transport g k Phi kp a b i) := by
  funext i
  simp [HarmonicResidual.transport, frame, differentiate_pull, angularDifferentiate_pull,
    rotate_pull, coefficients_add, coefficients_mul, coefficients_constant]

noncomputable def label (e : D ≃ₗᵢ[ℝ] E) (d : HarmonicResidual.LabelData E) :
    HarmonicResidual.LabelData D where
  frequency := d.frequency
  phase := fun x => d.phase (e x)
  angularFrequency := d.angularFrequency
  velocity := fun i => coefficients e (d.velocity i)
  pressure := coefficients e d.pressure
  gaussian := fun i => coefficients e (d.gaussian i)
  aliasError := fun i => coefficients e (d.aliasError i)

theorem contextFrame_pull (e : D ≃ₗᵢ[ℝ] E) c n :
    HarmonicResidual.contextFrame (context e c) n = frame e (HarmonicResidual.contextFrame c n) := by
  unfold HarmonicResidual.contextFrame context operators frame
  congr 1 <;> funext x <;> simp [vector, ParticularWaveBounds.reindexVector, map_add, map_smul, map_sub]

/-- Exact reindexing of the stripped nonzero coefficients of the actual
current-state residual, including Gaussian and alias subtraction. -/
theorem residualBlock_pull (e : D ≃ₗᵢ[ℝ] E)
    c u
    b G A :
    HarmonicResidual.residualBlock (context e c) (state e u) (block e b)
      (blockCoefficients e G) (blockCoefficients e A) =
      block e (HarmonicResidual.residualBlock c u b G A) := by
  change CorrectionState.HarmonicBlock.mk _ _ _ _ _ = CorrectionState.HarmonicBlock.mk _ _ _ _ _
  congr 1
  · have contextBase_pull (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) (n : ℕ) :
        HarmonicResidual.contextBase (context e c) n = fun x => HarmonicResidual.contextBase c n (e x) := rfl
    have stateMean_pull (e : D ≃ₗᵢ[ℝ] E) (u : CorrectionState.State E) (n : ℕ) :
        HarmonicResidual.stateMean (state e u) n = fun x => HarmonicResidual.stateMean u n (e x) := rfl
    funext n
    rw [(fun e b
      (G A : HarmonicResidual.BlockCoefficients E) n ↦ show HarmonicResidual.ofBlock (block e b) (blockCoefficients e G) (blockCoefficients e A) n =
        label e (HarmonicResidual.ofBlock b G A n) by
        simp [HarmonicResidual.ofBlock, block, realCoefficients_pull]
        rfl), contextFrame_pull, contextBase_pull, stateMean_pull, (fun e d
      g (B M : E → ComplexVector) ↦ show (label e d).waveResidualCoefficients (frame e g) (fun x => B (e x)) (fun x => M (e x)) =
        fun i => coefficients e (d.waveResidualCoefficients g B M i) by
        funext i
        simp [HarmonicResidual.LabelData.waveResidualCoefficients, (fun (e : D ≃ₗᵢ[ℝ] E) d
            g (B M : E → ComplexVector) ↦ show (label e d).residualCoefficients (frame e g) (fun x => B (e x)) (fun x => M (e x)) =
              fun i => coefficients e (d.residualCoefficients g B M i) by
            have hA : HarmonicResidual.constantVector ((fun x => B (e x)) + (fun x => M (e x))) =
                fun i => coefficients e (HarmonicResidual.constantVector (B + M) i) :=
              (fun B ↦ show HarmonicResidual.constantVector (fun x => B (e x)) =
             fun i => coefficients e (HarmonicResidual.constantVector B i) by
                  funext i
                  exact (coefficients_constant e (B · i)).symm) (B + M)
            funext i
            unfold HarmonicResidual.LabelData.residualCoefficients
            simp [label]
            rw [← realCoefficients_pull, coefficients_sub, coefficients_sub, hA,
              (fun e g
                k Phi kp (B a : HarmonicResidual.VectorCoefficients E)
                p ↦ show HarmonicResidual.nonlinearResidual (frame e g) k (fun x => Phi (e x)) kp
                  (fun i => coefficients e (B i)) (fun i => coefficients e (a i)) (coefficients e p) =
                  fun i => coefficients e (HarmonicResidual.nonlinearResidual g k Phi kp B a p i) by
                  funext i
                  simp [HarmonicResidual.nonlinearResidual, (fun (e : D ≃ₗᵢ[ℝ] E) g
                      k Phi kp (B a : HarmonicResidual.VectorCoefficients E)
                      p ↦ show HarmonicResidual.linearResidual (frame e g) k (fun x => Phi (e x)) kp
                        (fun i => coefficients e (B i)) (fun i => coefficients e (a i)) (coefficients e p) =
                        fun i => coefficients e (HarmonicResidual.linearResidual g k Phi kp B a p i) by
                      funext i
                      simp [HarmonicResidual.linearResidual, transportCoefficients_pull, (fun (e : D ≃ₗᵢ[ℝ] E) g
                          k Phi kp a ↦ show HarmonicResidual.vectorLaplacian (frame e g) k (fun x => Phi (e x)) kp
                            (fun i => coefficients e (a i)) =
                            fun i => coefficients e (HarmonicResidual.vectorLaplacian g k Phi kp a i) by
                          funext i
                          simp [HarmonicResidual.vectorLaplacian, (fun (e : D ≃ₗᵢ[ℝ] E) g
                              k Phi kp a ↦ show HarmonicResidual.scalarLaplacian (frame e g) k (fun x => Phi (e x)) kp (coefficients e a) =
                                coefficients e (HarmonicResidual.scalarLaplacian g k Phi kp a) by
                              simp [HarmonicResidual.scalarLaplacian, frame, coefficients_add, coefficients_mul,
                                coefficients_constant, differentiate_pull, angularDifferentiate_pull]), angularDifferentiate_pull, rotate_pull]
                          simp [frame, coefficients_add,
                            coefficients_mul, coefficients_constant]),
                        (fun (e : D ≃ₗᵢ[ℝ] E) g
                          k Phi kp a ↦ show HarmonicResidual.gradient (frame e g) k (fun x => Phi (e x)) kp (coefficients e a) =
                            fun i => coefficients e (HarmonicResidual.gradient g k Phi kp a i) by
                            funext i
                            fin_cases i <;> simp [HarmonicResidual.gradient, frame, differentiate_pull,
                              angularDifferentiate_pull, coefficients_mul, coefficients_constant])]
                      simp [frame, differentiate_pull, coefficients_add,
                        coefficients_sub, coefficients_mul, coefficients_constant]),
                    transportCoefficients_pull, coefficients_add])]),
          (fun (e : D ≃ₗᵢ[ℝ] E) a ↦ show HarmonicResidual.nonconstant (coefficients e a) =
              coefficients e (HarmonicResidual.nonconstant a) by
              ext j x
              by_cases hj : j = 0
              · subst j
                simp [HarmonicResidual.nonconstant]
              · simp [HarmonicResidual.nonconstant, hj])])]
    rfl
  · ext j x
    simp [HarmonicResidual.residualBlock]

/-! ## The full differential residual -/

theorem scalarLaplacian_component_pull {ι : Type*} e R
    Vr Vt Vz (f : E → ι → F) i (x : D) :
    cylindricalLaplacian (fun y => R (e y))
      (vector e Vr) (vector e Vt) (vector e Vz) (fun y => f (e y) i) x =
      cylindricalLaplacian R Vr Vt Vz (f · i) (e x) := by
  exact (fun f ↦ show cylindricalLaplacian (fun y => R (e y))
   (vector e Vr) (vector e Vt) (vector e Vz) (fun y => f (e y)) x =
   cylindricalLaplacian R Vr Vt Vz f (e x) by simp [cylindricalLaplacian, along_pull]) (f · i)

theorem linearResidual_field_pull e epsilon R
    Vr Vt Vz Vtime B a (p : E → ℂ) (x : D) :
    LinearWaveResidual.linearResidual epsilon (fun y => R (e y))
      (vector e Vr) (vector e Vt) (vector e Vz) (vector e Vtime)
      (fun y => B (e y)) (fun y => a (e y)) (fun y => p (e y)) x =
      LinearWaveResidual.linearResidual epsilon R Vr Vt Vz Vtime B a p (e x) := by
  funext i
  simp [LinearWaveResidual.linearResidual, LinearWaveResidual.gradient,
    (fun e R
      (Vr Vt Vz : E → E) (u v : E → ComplexVector) (x : D) ↦ show LinearWaveResidual.transport (fun y => R (e y)) (vector e Vr) (vector e Vt) (vector e Vz)
        (fun y => u (e y)) (fun y => v (e y)) x =
        LinearWaveResidual.transport R Vr Vt Vz u v (e x) by
        funext i
        simp [LinearWaveResidual.transport, along_pull_component]), (fun e R
      (Vr Vt Vz : E → E) a (x : D) ↦ show cylindricalVectorLaplacian (fun y => R (e y))
        (vector e Vr) (vector e Vt) (vector e Vz) (fun y => a (e y)) x =
        cylindricalVectorLaplacian R Vr Vt Vz a (e x) by
        funext i
        simp [cylindricalVectorLaplacian, scalarLaplacian_component_pull,
          along_pull_component]), along_pull, along_pull_component]

theorem radialDirection_pull (e : D ≃ₗᵢ[ℝ] E) c n :
    LiftedMeanResidual.radialDirection (context e c) n =
      vector (cylinder e) (LiftedMeanResidual.radialDirection c n) := by
  funext x
  simp [LiftedMeanResidual.radialDirection, LiftedMeanResidual.liftDirection,
    LiftedMeanResidual.radialVector, context, operators, vector, ParticularWaveBounds.reindexVector,
    cylinder_apply, cylinder_symm_apply, map_add, map_smul]

theorem axialDirection_pull (e : D ≃ₗᵢ[ℝ] E) c n :
    LiftedMeanResidual.axialDirection (context e c) n =
      vector (cylinder e) (LiftedMeanResidual.axialDirection c n) := by
  funext x
  simp [LiftedMeanResidual.axialDirection, LiftedMeanResidual.liftDirection,
    LiftedMeanResidual.axialVector, context, operators, vector, ParticularWaveBounds.reindexVector, cylinder_symm_apply, map_smul]

theorem timeDirection_pull (e : D ≃ₗᵢ[ℝ] E) c n :
    LiftedMeanResidual.timeDirection (context e c) n =
      vector (cylinder e) (LiftedMeanResidual.timeDirection c n) := by
  funext x
  simp [LiftedMeanResidual.timeDirection, LiftedMeanResidual.liftDirection,
    LiftedMeanResidual.temporalVector, context, operators, vector, ParticularWaveBounds.reindexVector, cylinder_symm_apply, map_sub, map_smul]

/-! ## Exact return from the alternate layout -/

theorem block_roundtrip (e : D ≃ₗᵢ[ℝ] E) b :
    block e (block e.symm b) = b := by
  cases b
  simp [block, (fun (e : D ≃ₗᵢ[ℝ] E) a ↦ show coefficients e (coefficients e.symm a) = a by
      ext j x
      simp [coefficients_apply, e.symm_apply_apply]), e.symm_apply_apply]

theorem context_roundtrip (e : D ≃ₗᵢ[ℝ] E) c :
    context e (context e.symm c) = c := by
  cases c with
  | mk o b t z =>
    cases o
    cases b
    simp [context, operators, triple, LinearIsometryEquiv.symm_symm,
      e.symm_apply_apply, (fun (e : D ≃ₗᵢ[ℝ] E) f ↦ show field e (field e.symm f) = f by
          funext n x
          exact congrArg (f n) (e.symm_apply_apply x))]

/-! ## The same weighted classes, without loss of exponents -/

noncomputable def strip (e : D ≃ₗᵢ[ℝ] E) (s : WeightedClasses.StripData E) :
    WeightedClasses.StripData D := ParticularWaveBounds.reindexStrip e s

/-! ## Real linearization and the mean equations -/

theorem block_bandLimited (e : D ≃ₗᵢ[ℝ] E) {b} {N}
    (hb : b.BandLimited N) : (block e b).BandLimited N :=
  ⟨fun n i => bandLimited_pull e (hb.1 n i), fun n => bandLimited_pull e (hb.2 n)⟩

/-! ## The actual association used by the wave assembly -/

section Association

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

end Association

end NavierStokes.StateReindex
