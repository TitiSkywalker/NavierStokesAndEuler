module

public import Euler.SobolevJointEvaluation
public import Euler.MeanSmoothRepresentative
public import Aesop.BuiltinRules
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Genuine Sobolev arrays and bounded spatial evaluation for ordinary L² translation orbits. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanOrdinaryLift
  EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerPressureSpatialRegularity EulerCylinderSobolevSpace EulerSobolevPointEvaluation

open scoped ContDiff

local instance instFactLtRealOfNat_euler_MeanOrbitSobolev : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def coordinateTuple {n : ℕ} (w : Fin n → Fin 4) : Fin n → Space :=
  fun i => (standardDirection (w i)).1

/-- Iterating an actual strong orbit derivative is the same as evaluating the next full tensor. -/
theorem iteratedFDeriv_orbitDerivative (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (v : Space) (n : ℕ) (a : Space) (m : Fin n → Space) :
    iteratedFDeriv ℝ n (fun b : Space => EulerMeanSolenoidal.translation b (orbitDerivative u v)) a m =
      iteratedFDeriv ℝ (n+1) (fun b : Space => EulerMeanSolenoidal.translation b u) a (Fin.snoc m v) := by
  let F : Space → EulerMeanSolenoidal.L2 := fun b => EulerMeanSolenoidal.translation b u
  have He := congrArg (fun G => G m) ((ContinuousLinearMap.apply ℝ EulerMeanSolenoidal.L2 v).iteratedFDeriv_comp_left
      (hu.fderiv_right (m := ∞) (by simp)).contDiffAt (x := a) (i := n) (by simp))
  change iteratedFDeriv ℝ n (fun b => fderiv ℝ F b v) a m =
    iteratedFDeriv ℝ n (fderiv ℝ F) a m v at He
  rw [(funext fun b => orbitDerivative_translation u hu v b : (fun b : Space => EulerMeanSolenoidal.translation b (orbitDerivative u v)) =
      fun b : Space => fderiv ℝ F b v), He, iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

/-- The coordinates of the constructed jet are actual ordinary-space derivative tensors. -/
theorem ordinarySpatialJet_word (n q : ℕ) (hn : n ≤ q) (u : EulerMeanSolenoidal.L2)
    (hu : SmoothOrbit u) (w : Fin n → Fin 4) :
    (ordinarySpatialJet q u hu).word w = ordinaryLift
      (iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a u) 0 (coordinateTuple w)) := by
  induction n generalizing q u with
  | zero =>
    simp only [SpatialJet.word_zero, iteratedFDeriv_zero_apply,
      EulerMeanSolenoidal.translation_zero]
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [ordinarySpatialJet, SpatialJet.word_succ]
      rw [ih q (by omega) (orbitDerivative u (standardDirection (w (Fin.last n))).1)
        (orbitDerivative_smooth u hu (standardDirection (w (Fin.last n))).1) (Fin.init w)]
      simp only [iteratedFDeriv_orbitDerivative u hu]
      congr 2
      change Fin.snoc (Fin.init (coordinateTuple w)) ((coordinateTuple w) (Fin.last n)) = coordinateTuple w
      exact Fin.snoc_init_self _

/-- A concrete element of the previously constructed complete cylinder Sobolev space. -/
def ordinarySobolev (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) : SobolevSpace 1 q :=
  ofJet 1 (ordinarySpatialJet q u hu)

@[simp] theorem ordinarySobolev_value (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    value 1 (ordinarySobolev q u hu) = ordinaryLift u := value_ofJet 1 _

theorem ordinarySobolev_coordinate (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (w : SobolevWord q) :
    (ordinarySobolev q u hu).val w = ordinaryLift
      (iteratedFDeriv ℝ w.1.val (fun a : Space => EulerMeanSolenoidal.translation a u) 0
        (coordinateTuple w.2)) :=
  ordinarySpatialJet_word w.1.val q (Nat.le_of_lt_succ w.1.isLt) u hu w.2

/-- The finite Sobolev array is bounded directly by actual L² orbit-derivative norms. -/
theorem ordinarySobolev_norm_le (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    ‖ordinarySobolev q u hu‖ ≤ ∑ n ∈ Finset.range (q+1),
      ‖iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a u) 0‖ := by
  change ‖(ordinarySobolev q u hu).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).2
  intro w
  simp only [ordinarySobolev_coordinate, LinearIsometry.norm_map]
  apply ((iteratedFDeriv ℝ w.1.val
      (fun a : Space => EulerMeanSolenoidal.translation a u) 0).unit_le_opNorm ((fun {n : ℕ} (w : Fin n → Fin 4) ↦ show ‖coordinateTuple w‖ ≤ 1 by
          apply (pi_norm_le_iff_of_nonneg zero_le_one).2
          intro j
          exact (fun (i : Fin 4) ↦ show ‖(standardDirection i).1‖ ≤ 1 by
              refine Fin.cases ?_ (fun k => ?_) i
              · simp only [standardDirection_zero, norm_zero, zero_le_one]
              · simp only [standardDirection_succ, PiLp.norm_single, norm_one, le_refl]) (w j)) w.2)).trans
  exact Finset.single_le_sum
    (f := fun n => ‖iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a u) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 w.1.isLt)

/-- Continuity of finitely many actual derivative tensors gives continuity in genuine Sobolev norm. -/
theorem ordinarySobolev_continuous {T : Type*} [TopologicalSpace T]
    (q : ℕ) (u : T → EulerMeanSolenoidal.L2) (hu : ∀ t, SmoothOrbit (u t))
    (hjet : ∀ n ≤ q, Continuous
      (fun t => iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (u t)) 0)) :
    Continuous (fun t => ordinarySobolev q (u t) (hu t)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  change Continuous (fun t => (ordinarySobolev q (u t) (hu t)).val w)
  rw [(funext fun t => ordinarySobolev_coordinate q (u t) (hu t) w : (fun t => (ordinarySobolev q (u t) (hu t)).val w) =
      fun t => ordinaryLift
        (iteratedFDeriv ℝ w.1.val (fun a : Space => EulerMeanSolenoidal.translation a (u t)) 0
          (coordinateTuple w.2)))]
  exact ordinaryLift.continuous.comp
    ((continuous_eval_const (coordinateTuple w.2)).comp
      (hjet w.1.val (Nat.le_of_lt_succ w.1.isLt)))

end EulerMeanSmoothRepresentative
