module

public import Euler.LinearDuhamelOperator
public import Euler.ContinuousPathCalculus
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Genuine parameter regularity of the forced initial value problem

The homogeneous evolutions need not have assumed parameter derivatives. The
constructed solution is the actual inverse of a smooth Volterra operator on a
fixed continuous-path Banach space. Operator inversion therefore proves its
parameter smoothness from coefficient and data smoothness alone.
-/

noncomputable section


namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

namespace Evolution

variable (U : Evolution T hT B)

/-- The constructed Volterra inverse is the canonical continuous-linear-map inverse. -/
theorem volterraInverse_eq_mapInverse : U.volterraInverse = (volterraOperator T hT B).inverse := by
  calc
    U.volterraInverse = (U.volterraEquiv.symm :
      C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := rfl
    _ = (U.volterraEquiv : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)).inverse :=
      (inverse_equiv U.volterraEquiv).symm
    _ = _ := rfl

/-- The actual forced solution is obtained by this genuine Volterra inverse. -/
theorem solution_eq_volterraInverse f a₀ :
    U.solution f a₀ = U.volterraInverse
      ((const ℝ (Icc (0 : ℝ) T)) a₀ + integral T hT f) := by
  calc
    U.solution f a₀ = U.volterraInverse (volterraOperator T hT B (U.solution f a₀)) :=
      (U.volterra_inverse_operator _).symm
    _ = _ := congrArg U.volterraInverse (show volterraOperator T hT B (U.solution f a₀) =
      (const ℝ (Icc (0 : ℝ) T)) a₀ + integral T hT f by
        change U.solution f a₀ - integral T hT (multiplier B (U.solution f a₀)) = _
        calc
          _ = ((const ℝ (Icc (0 : ℝ) T)) a₀ +
              integral T hT (multiplier B (U.solution f a₀) + f)) -
              integral T hT (multiplier B (U.solution f a₀)) :=
            congrArg (· - integral T hT (multiplier B (U.solution f a₀)))
              (U.solution_integral f a₀)
          _ = _ := by rw [map_add]; abel)

end Evolution

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E))

/-- Smooth coefficients give a genuinely smooth Volterra operator family. -/
theorem volterraOperator_contDiff {n} (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x => volterraOperator T hT (B x)) := contDiff_const.sub (contDiff_const.clm_comp (contDiff_multiplier B hB))

/-- Parameter smoothness of the actual inverse requires no parameter regularity
assumption on the chosen homogeneous fundamental evolutions. -/
theorem volterraInverse_contDiff (U : ∀ x, Evolution T hT (B x)) {n}
    (hB : ContDiff ℝ n B) : ContDiff ℝ n (fun x => (U x).volterraInverse) := by
  rw [(show (fun x => (U x).volterraInverse) = fun x => (volterraOperator T hT (B x)).inverse by
      funext x
      exact (U x).volterraInverse_eq_mapInverse), contDiff_iff_contDiffAt]
  intro x
  exact (show ContDiffAt ℝ n inverse (volterraOperator T hT (B x)) by
      change ContDiffAt ℝ n inverse
        ((U x).volterraEquiv : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E))
      exact contDiffAt_map_inverse (U x).volterraEquiv).comp x (volterraOperator_contDiff T hT B hB).contDiffAt

/-- The integral construction is genuinely smooth in parameters whenever the
coefficient, initial data and forcing are smooth in their actual Banach norms. -/
theorem solution_contDiff (U : ∀ x, Evolution T hT (B x))
    f a₀ {n}
    (hB : ContDiff ℝ n B) (hf : ContDiff ℝ n f) (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (fun x => (U x).solution (f x) (a₀ x)) := by
  rw [(show (fun x => (U x).solution (f x) (a₀ x)) = fun x => (U x).volterraInverse
      ((const ℝ (Icc (0 : ℝ) T)) (a₀ x) + integral T hT (f x)) by
      funext x
      exact (U x).solution_eq_volterraInverse (f x) (a₀ x))]
  exact (volterraInverse_contDiff T hT B U hB).clm_apply
    (((const ℝ (Icc (0 : ℝ) T)).contDiff.comp ha₀).add
      ((integral T hT).contDiff.comp hf))

end EulerLinearDuhamel
