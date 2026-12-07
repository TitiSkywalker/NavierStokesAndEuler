module

public import NavierStokes.HarmonicResidual
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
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
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# Grouping the actual residual with an independent axisymmetric alias

The alias removed from the good residual may contain an arbitrary function
of the non-angular variables in addition to the finite harmonic label sums.
Subtracting that function changes the angular mean by the same amount and
leaves the nonconstant residual unchanged.  The needed angular integrability
is derived from the represented finite harmonic fields, with no regularity
or support assumption on the independent alias.
-/

noncomputable section

namespace NavierStokes.AxisymmetricResidualGrouping

open Set Function Filter MeasureTheory CorrectionState
open scoped Topology ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Lift an arbitrary mean vector to a field constant in the angular variable. -/
noncomputable def axisymmetricLift (a : MeanVector D) : Oscillation D :=
  fun n x => a n x.1

/-- Add an independent alias without changing any velocity or pressure field. -/
noncomputable def addAxisymmetricAlias (s : State D) (a : MeanVector D) : State D :=
  { s with errors := { s.errors with aliasError := s.errors.aliasError + axisymmetricLift a } }

/-- Remove precisely the specified independent alias from the stored errors. -/
noncomputable def eraseAxisymmetricAlias (s : State D) (a : MeanVector D) : State D :=
  { s with errors := { s.errors with aliasError := s.errors.aliasError - axisymmetricLift a } }

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
@[simp] theorem add_eraseAxisymmetricAlias (s : State D) (a : MeanVector D) :
    addAxisymmetricAlias (eraseAxisymmetricAlias s a) a = s := by
  simp [addAxisymmetricAlias, eraseAxisymmetricAlias]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
@[simp] theorem erase_addAxisymmetricAlias (s : State D) (a : MeanVector D) :
    eraseAxisymmetricAlias (addAxisymmetricAlias s a) a = s := by
  simp [addAxisymmetricAlias, eraseAxisymmetricAlias]

@[simp] theorem stateFullResidual_addAxisymmetricAlias (c : Context D) (s : State D)
    (a : MeanVector D) :
    HarmonicResidual.stateFullResidual c (addAxisymmetricAlias s a) =
      HarmonicResidual.stateFullResidual c s := rfl

@[simp] theorem stateFullResidual_eraseAxisymmetricAlias (c : Context D) (s : State D)
    (a : MeanVector D) :
    HarmonicResidual.stateFullResidual c (eraseAxisymmetricAlias s a) =
      HarmonicResidual.stateFullResidual c s := rfl

theorem stateGoodResidual_addAxisymmetricAlias (c : Context D) (s : State D)
    (a : MeanVector D) (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    HarmonicResidual.stateGoodResidual c (addAxisymmetricAlias s a) n x i =
      HarmonicResidual.stateGoodResidual c s n x i - a n x.1 i := by
  simp only [HarmonicResidual.stateGoodResidual, Pi.sub_apply]
  rw [stateFullResidual_addAxisymmetricAlias]
  simp only [ExcludedErrors.total,
    addAxisymmetricAlias, axisymmetricLift, Pi.add_apply]
  ring

theorem stateGoodResidual_eraseAxisymmetricAlias (c : Context D) (s : State D)
    (a : MeanVector D) (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    HarmonicResidual.stateGoodResidual c (eraseAxisymmetricAlias s a) n x i =
      HarmonicResidual.stateGoodResidual c s n x i + a n x.1 i := by
  simp only [HarmonicResidual.stateGoodResidual, Pi.sub_apply]
  rw [stateFullResidual_eraseAxisymmetricAlias]
  simp only [ExcludedErrors.total,
    eraseAxisymmetricAlias, axisymmetricLift, Pi.add_apply, Pi.sub_apply]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Angular integration needs integrability only on this one fiber. -/
theorem angularAverage_sub_axisymmetric (f : OscillatoryScalar D) (a : ScalarField D)
    (n : ℕ) (x : D)
    (hf : IntervalIntegrable (fun θ => f n (x, θ)) volume 0 (2 * Real.pi)) :
    angularAverage (fun m y => f m y - a m y.1) n x =
      angularAverage f n x - a n x := by
  simp only [angularAverage]
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- Adding an arbitrary axisymmetric alias leaves the nonconstant residual
unchanged on every angular fiber on which the original residual is integrable. -/
theorem stateGoodWaveResidual_addAxisymmetricAlias (c : Context D) (s : State D)
    (a : MeanVector D) (n : ℕ) (x : D × ℝ) (i : Fin 3)
    (hf : IntervalIntegrable
      (fun θ => HarmonicResidual.stateGoodResidual c s n (x.1, θ) i)
      volume 0 (2 * Real.pi)) :
    HarmonicResidual.stateGoodWaveResidual c (addAxisymmetricAlias s a) n x i =
      HarmonicResidual.stateGoodWaveResidual c s n x i := by
  simp only [HarmonicResidual.stateGoodWaveResidual]
  simp_rw [stateGoodResidual_addAxisymmetricAlias]
  rw [angularAverage_sub_axisymmetric
    (fun m y => HarmonicResidual.stateGoodResidual c s m y i)
    (fun m y => a m y i) n x.1 hf]
  ring

/-- The finite label representation keeps the independent zero mode explicit. -/
structure Representation {ι : Type*} (labels : ℕ → Finset ι)
    (blocks : ι → HarmonicBlock D)
    (gaussianCoeffs aliasCoeffs : ι → HarmonicResidual.BlockCoefficients D)
    (s : State D) (axis : MeanVector D) : Prop where
  velocity : ∀ n x i, s.oscillation n x i = ∑ l ∈ labels n, (blocks l).oscillation n x i
  pressure : ∀ n x, s.oscillatoryPressure n x =
    ∑ l ∈ labels n, (blocks l).oscillatoryPressure n x
  gaussian : ∀ n x i, s.errors.gaussian n x i =
    ∑ l ∈ labels n,
      ((HarmonicResidual.ofBlock (blocks l) (gaussianCoeffs l) (aliasCoeffs l) n).gaussianField x i).re
  aliasError : ∀ n x i, s.errors.aliasError n x i =
    (∑ l ∈ labels n,
      ((HarmonicResidual.ofBlock (blocks l) (gaussianCoeffs l) (aliasCoeffs l) n).aliasField x i).re) +
      axis n x.1 i

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem Representation.erase {ι : Type*} {labels : ℕ → Finset ι}
    {blocks : ι → HarmonicBlock D}
    {gaussian aliasCoeffs : ι → HarmonicResidual.BlockCoefficients D}
    {s : State D} {axis : MeanVector D}
    (h : Representation labels blocks gaussian aliasCoeffs s axis) :
    HarmonicResidual.BlockRepresentation labels blocks gaussian aliasCoeffs
      (eraseAxisymmetricAlias s axis) where
  velocity := h.velocity
  pressure := h.pressure
  gaussian := h.gaussian
  aliasError := by
    intro n x i
    change s.errors.aliasError n x i - axis n x.1 i = _
    rw [h.aliasError]
    exact add_sub_cancel_right _ _

@[simp] theorem residualBlock_erase (c : Context D) (s : State D) (axis : MeanVector D)
    (b : HarmonicBlock D) (gaussian aliasCoeffs : HarmonicResidual.BlockCoefficients D) :
    HarmonicResidual.residualBlock c (eraseAxisymmetricAlias s axis) b gaussian aliasCoeffs =
      HarmonicResidual.residualBlock c s b gaussian aliasCoeffs := rfl

@[simp] theorem stateMeanCoefficientValue_erase {ι : Type*} (labels : ℕ → Finset ι)
    (blocks : ι → HarmonicBlock D)
    (gaussian aliasCoeffs : ι → HarmonicResidual.BlockCoefficients D)
    (c : Context D) (s : State D) (axis : MeanVector D) :
    HarmonicResidual.stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c
      (eraseAxisymmetricAlias s axis) =
      HarmonicResidual.stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s := rfl

end NavierStokes.AxisymmetricResidualGrouping
