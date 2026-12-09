module

public import Euler.CylinderSmoothOrbit
public import Aesop.BuiltinRules
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Fin

@[expose] public section

/-!
# Actual cylinder Sobolev arrays of smooth mixed translation orbits

Every coordinate is the literal L² derivative in its ordered spatial/angular
word. The complete Sobolev norm is bounded by the exact finite word sum, and
uniform-time mixed orbit regularity yields a continuous Sobolev path.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerPressureSpatialRegularity
  EulerLpCylinderTranslation EulerCylinderSobolevSpace EulerParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Iterating a genuine orbit derivative equals the next actual tensor derivative. -/
theorem iteratedFDeriv_orbitDerivative u (hu : SmoothOrbit period u)
    v n a m :
    iteratedFDeriv ℝ n (fun b => translate period b (orbitDerivative period u v)) a m =
      iteratedFDeriv ℝ (n+1) (fun b => translate period b u) a (snoc m v) := by
  let F : LiftTangent → LiftL2 period := fun b => translate period b u
  have he := congrArg (· m) ((apply ℝ (LiftL2 period) v).iteratedFDeriv_comp_left
      (hu.fderiv_right (m := ∞) (by simp)).contDiffAt (x := a) (i := n) (by simp))
  change iteratedFDeriv ℝ n (fderiv ℝ F · v) a m =
    iteratedFDeriv ℝ n (fderiv ℝ F) a m v at he
  rw [(funext (orbitDerivative_translation period u hu v ·) : (fun b => translate period b (orbitDerivative period u v)) =
      fun b => fderiv ℝ F b v),he,iteratedFDeriv_succ_apply_right]
  simp [init_snoc,snoc_last]
  rfl

/-- Each actual strong jet word is its ordered mixed derivative in the true L² orbit. -/
theorem spatialJet_word n q (hn : n ≤ q) u
    hu (w : Fin n → Fin 4) :
    (spatialJet period q u hu).word w =
      wordDerivative standardDirection (fun a => translate period a u) w 0 := by
  induction n generalizing q u with
  | zero => simp [SpatialJet.word_zero,wordDerivative_zero,translate_zero]
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [spatialJet,SpatialJet.word_succ]
      rw [ih q (by omega) (orbitDerivative period u (standardDirection (w (last n))))
        (orbitDerivative_smooth period u hu (standardDirection (w (last n)))) (init w)]
      unfold wordDerivative
      rw [iteratedFDeriv_orbitDerivative period u hu]
      congr 1
      change snoc (init (fun j => standardDirection (w j)))
        (standardDirection (w (last n))) = (fun j => standardDirection (w j))
      exact snoc_init_self (fun j => standardDirection (w j))

/-- The actual coordinates of the complete Sobolev realization. -/
theorem sobolev_coordinate q u hu
    w :
    (sobolev period q u hu).val w =
      wordDerivative standardDirection (fun a => translate period a u) w.2 0 :=
  spatialJet_word period w.1.val q (Nat.le_of_lt_succ w.1.isLt) u hu w.2

/-- A complete Sobolev norm is controlled by the genuine fixed-order word sum. -/
theorem sobolev_norm_le_baseSize q u hu :
    ‖sobolev period q u hu‖ ≤ baseSize standardDirection q (fun a => translate period a u) 0 := by
  change ‖(sobolev period q u hu).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (baseSize_nonneg _ _ _ _)).2
  intro w
  rw [sobolev_coordinate]
  calc
    _ ≤ wordSum standardDirection (fun a => translate period a u) w.1.val 0 :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ w.2)
    _ ≤ _ := Finset.single_le_sum (fun n _ => wordSum_nonneg _ _ n _) (Finset.mem_range.2 w.1.isLt)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Every time slice inherits genuine full mixed orbit smoothness. -/
theorem path_evaluation_smooth (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate period a p)) t :
    SmoothOrbit period (p t) := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,LiftL2 period)) (F := LiftL2 period) (ContinuousMap.evalCLM ℝ t)).comp hp

/-- A time-slice word is evaluation of the actual uniform-time derivative word. -/
theorem path_word_evaluation (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate period a p))
    {n} (w : Fin n → Fin 4) t :
    wordDerivative standardDirection (fun a => translate period a (p t)) w 0 =
      wordDerivative standardDirection (fun a => pathTranslate period a p) w 0 t := congrArg (fun D => D (fun j => standardDirection (w j))) ((ContinuousMap.evalCLM ℝ t : C(K,LiftL2 period) →L[ℝ] LiftL2 period).iteratedFDeriv_comp_left
      (hp.contDiffAt (x := (0 : LiftTangent))) (i := n) (by simp))

/-- Genuine uniform-time mixed regularity gives continuity in every complete Sobolev norm. -/
theorem path_sobolev_continuous q (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate period a p)) :
    Continuous (fun t => sobolev period q (p t) (path_evaluation_smooth period p hp t)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  change Continuous (fun t => (sobolev period q (p t) (path_evaluation_smooth period p hp t)).val w)
  rw [(show (fun t => (sobolev period q (p t) (path_evaluation_smooth period p hp t)).val w) =
      fun t => wordDerivative standardDirection (fun a => pathTranslate period a p) w.2 0 t by
      funext t
      rw [sobolev_coordinate,path_word_evaluation period p hp])]
  exact (wordDerivative standardDirection (fun a => pathTranslate period a p) w.2 0).continuous

/-- The actual continuous Sobolev path. -/
def sobolevPath (q : ℕ) (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate period a p)) : C(K,SobolevSpace period q) :=
  ⟨fun t => sobolev period q (p t) (path_evaluation_smooth period p hp t),path_sobolev_continuous period q p hp⟩

@[simp] theorem sobolevPath_value q (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate period a p)) t :
    value period (sobolevPath period q p hp t) = p t := sobolev_value period q _ _


end EulerCylinderSmoothOrbit
