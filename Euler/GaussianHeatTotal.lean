module

public import Euler.GaussianHeatSmoothing
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Notation
public import Init.Data.List.OfFn
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The genuine four-coordinate cylinder heat semigroup and simultaneous derivative gain. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A finite product of commuting directional Gaussian averages. -/
def heatList (directions : List LiftTangent) (v : ℝ≥0) (f : LiftL2 period) : LiftL2 period :=
  match directions with
  | [] => f
  | a :: tail => lineHeat period a v (heatList tail v f)

theorem heatList_norm_le directions v f :
    ‖heatList period directions v f‖ ≤ ‖f‖ := by
  induction directions with
  | nil => rfl
  | cons a tail ih => exact (lineHeat_norm_le period a v _).trans ih

theorem heatList_add directions v f g :
    heatList period directions v (f+g) = heatList period directions v f + heatList period directions v g := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp [heatList, ih, lineHeat_add]

theorem heatList_smul directions v (c : ℝ) f :
    heatList period directions v (c • f) = c • heatList period directions v f := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp [heatList, ih, lineHeat_smul]

def heatListOperator (directions : List LiftTangent) (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := heatList period directions v
      map_add' := heatList_add period directions v
      map_smul' := heatList_smul period directions v }
    1 (fun f => by simpa using heatList_norm_le period directions v f)

@[simp] theorem heatListOperator_apply directions v f :
    heatListOperator period directions v f = heatList period directions v f := rfl

@[simp] theorem heatList_zero directions f :
    heatList period directions 0 f = f := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp [heatList, lineHeat_zero, ih]

/-- Joint continuity follows from contraction in the field and strong continuity in variance. -/
theorem lineHeat_joint_continuous a :
    Continuous (fun p : ℝ≥0 × LiftL2 period => lineHeat period a p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨δ, hδ, hδbound⟩ := ((Metric.continuousAt_iff.1 ((lineHeat_continuous period a p.2).continuousAt : ContinuousAt (fun v => lineHeat period a v p.2) p.1)) (ε/2) (by linarith))
  refine ⟨min δ (ε/2), lt_min hδ (by linarith), ?_⟩
  intro q hq
  have hA : dist q.2 p.2 < ε/2 := (show dist q.2 p.2 ≤ dist q p by exact le_max_right _ _).trans_lt ((lt_min_iff.1 hq).2)
  have h := dist_triangle (lineHeat period a q.1 q.2) (lineHeat period a q.1 p.2) (lineHeat period a p.1 p.2)
  have ha := (fun v (f g : LiftL2 period) ↦ show dist (lineHeat period a v f) (lineHeat period a v g) ≤ dist f g by
      change dist (lineHeatOperator period a v f) (lineHeatOperator period a v g) ≤ dist f g
      simp only [dist_eq_norm, ← map_sub]
      exact lineHeat_norm_le period a v (f-g)) q.1 q.2 p.2
  have hb := hδbound ((show dist q.1 p.1 ≤ dist q p by exact le_max_left _ _).trans_lt ((lt_min_iff.1 hq).1) : dist q.1 p.1 < δ)
  linarith

/-- The four actual commuting standard coordinate directions on R³×T. -/
def cylinderDirections : List LiftTangent := List.ofFn standardDirection

/-- The actual cylinder heat semigroup, parameterized by Gaussian variance. -/
def cylinderHeat (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  heatListOperator period cylinderDirections v

theorem cylinderHeat_norm_le v f : ‖cylinderHeat period v f‖ ≤ ‖f‖ :=
  heatList_norm_le period cylinderDirections v f

@[simp] theorem cylinderHeat_zero f : cylinderHeat period 0 f = f :=
  heatList_zero period cylinderDirections f

theorem cylinderHeat_semigroup v w f :
    cylinderHeat period v (cylinderHeat period w f) = cylinderHeat period (v+w) f := (fun (directions : List LiftTangent) ↦ show heatList period directions v (heatList period directions w f) = heatList period directions (v+w) f by
      induction directions with
      | nil => rfl
      | cons a tail ih =>
        rw [heatList, heatList, heatList, (fun (directions : List LiftTangent) (a : LiftTangent)
            (v w : ℝ≥0) (f : LiftL2 period) ↦ show heatList period directions v (lineHeat period a w f) = lineHeat period a w (heatList period directions v f) by
            induction directions with
            | nil => rfl
            | cons b tail ih => rw [heatList, heatList, ih, lineHeat_commute]), lineHeat_semigroup, ih]) cylinderDirections

theorem cylinderHeat_continuous f : Continuous (fun v => cylinderHeat period v f) := (fun (directions : List LiftTangent) ↦ show Continuous (fun v : ℝ≥0 => heatList period directions v f) by
      induction directions with
      | nil => exact continuous_const
      | cons a tail ih => exact (lineHeat_joint_continuous period a).comp (continuous_id.prodMk ih)) cylinderDirections

theorem cylinderHeat_translation v a f :
    cylinderHeat period v (translation period a f) = translation period a (cylinderHeat period v f) := ((fun (directions : List LiftTangent) (b : LiftDomain period) ↦ show translation period b (heatList period directions v f) = heatList period directions v (translation period b f) by
      induction directions with
      | nil => rfl
      | cons a tail ih => rw [heatList, heatList, lineHeat_translation, ih]) cylinderDirections a).symm

/-- The actual heat average gains all four first derivatives with a uniform parabolic bound. -/
theorem cylinderHeat_one_derivative {v} (hv : 0 < v) f i :
    ∃ g,
      HasDerivAt (lineOrbit period (standardDirection i) (cylinderHeat period v f)) g 0 ∧
      ‖g‖ ≤ (gaussianAbsMoment 1 / Real.sqrt (v : ℝ)) * ‖f‖ := (fun (directions : List LiftTangent) (a : LiftTangent)
      (ha : a ∈ directions) {v : ℝ≥0} (hv : 0 < v) (f : LiftL2 period) ↦ show ∃ g : LiftL2 period,
        HasDerivAt (lineOrbit period a (heatList period directions v f)) g 0 ∧
        ‖g‖ ≤ (gaussianAbsMoment 1 / Real.sqrt (v : ℝ)) * ‖f‖ by
      induction directions with
      | nil => simp at ha
      | cons b tail ih =>
        rcases List.mem_cons.1 ha with hab | hat
        · subst b
          obtain ⟨g, hg, hgb⟩ := lineHeat_one_derivative period a hv (heatList period tail v f)
          refine ⟨g, hg, hgb.trans ?_⟩
          exact mul_le_mul_of_nonneg_left (heatList_norm_le period tail v f)
            (div_nonneg (gaussianAbsMoment_nonneg 1) (Real.sqrt_nonneg _))
        · obtain ⟨g, hg, hgb⟩ := ih hat
          refine ⟨lineHeat period b v g, lineHeat_strongDerivative period b a v _ g hg, ?_⟩
          exact (lineHeat_norm_le period b v g).trans hgb) cylinderDirections (standardDirection i)
    (List.mem_ofFn.2 ⟨i, rfl⟩) hv f

end EulerGaussianCylinderHeat
