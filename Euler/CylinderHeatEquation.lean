module

public import Euler.MetricHeatEnergy
public import Euler.StrongOperatorDerivative
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Notation
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
open List

@[expose] public section

/-! The genuine cylinder heat semigroup solves the Laplacian evolution equation. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerMetricHeatEnergy EulerStrongOperatorDerivative
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The real extension of a finite commuting heat product. -/
def realHeatList (directions : List LiftTangent) (t : ℝ) (f : LiftL2 period) : LiftL2 period :=
  match directions with
  | [] => f
  | a :: tail => realLineHeat period a t (realHeatList tail t f)

theorem realLineHeat_add a t f g :
    realLineHeat period a t (f+g) = realLineHeat period a t f + realLineHeat period a t g := by simp [realLineHeat_eq_toNNReal, lineHeat_add]

@[simp] theorem realHeatList_zero_field directions t :
    realHeatList period directions t 0 = 0 := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp [realHeatList, ih, realLineHeat_eq_toNNReal, ← lineHeatOperator_apply, map_zero]

@[simp] theorem realHeatList_zero_time directions f :
    realHeatList period directions 0 f = f := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp [realHeatList, realLineHeat_zero, ih]

theorem realHeatList_eq_toNNReal directions t f :
    realHeatList period directions t f = heatList period directions t.toNNReal f := by
  induction directions with
  | nil => rfl
  | cons a tail ih =>
    change realLineHeat period a t (realHeatList period tail t f) =
      lineHeat period a t.toNNReal (heatList period tail t.toNNReal f)
    rw [realLineHeat_eq_toNNReal, ih]

/-- Every strong coordinate derivative commutes with every finite heat product. -/
theorem realHeatList_strongDerivative directions a t
    f g (hD : HasDerivAt (lineOrbit period a f) g 0) :
    HasDerivAt (lineOrbit period a (realHeatList period directions t f))
      (realHeatList period directions t g) 0 := by
  induction directions with
  | nil => exact hD
  | cons b tail ih =>
    simp [realHeatList, realLineHeat_eq_toNNReal]
    exact lineHeat_strongDerivative period b a t.toNNReal _ _ ih

/-- The finite directional heat product has the sum of its actual second derivatives as generator. -/
theorem realHeatList_generator_pos {ι} (indices : List ι) direction
    f (df ddf : ι → LiftL2 period)
    (hD : ∀ i ∈ indices, HasDerivAt (lineOrbit period (direction i) f) (df i) 0)
    (hDD : ∀ i ∈ indices, HasDerivAt (lineOrbit period (direction i) (df i)) (ddf i) 0)
    {t} (ht : 0 < t) :
    HasDerivAt (realHeatList period (indices.map direction) · f)
      ((1/2 : ℝ) • realHeatList period (indices.map direction) t ((indices.map ddf).sum)) t := by
  induction indices with
  | nil => simpa [map_nil, sum_nil, realHeatList, smul_zero] using hasDerivAt_const t f
  | cons i tail ih =>
    have h := realLineHeat_varying_input period (direction i)
      (realHeatList period (tail.map direction) · f) t _ _ _ ht (ih (fun j hj => hD j (mem_cons_of_mem i hj)) (fun j hj => hDD j (mem_cons_of_mem i hj))) (realHeatList_strongDerivative period (tail.map direction) (direction i) t f (df i)
          (hD i (mem_cons_self ..))) (realHeatList_strongDerivative period (tail.map direction) (direction i) t (df i) (ddf i)
          (hDD i (mem_cons_self ..)))
    rw [(show realLineHeat period (direction i) t
          ((1/2 : ℝ) • realHeatList period (tail.map direction) t ((tail.map ddf).sum)) +
        (1/2 : ℝ) • realLineHeat period (direction i) t (realHeatList period (tail.map direction) t (ddf i)) =
        (1/2 : ℝ) • realHeatList period ((i::tail).map direction) t (((i::tail).map ddf).sum) by
        rw [(fun a (t c : ℝ) f ↦ show realLineHeat period a t (c • f) = c • realLineHeat period a t f by simp [realLineHeat_eq_toNNReal, lineHeat_smul]), ← smul_add, ← realLineHeat_add, ← (fun directions t (f g : LiftL2 period) ↦ show realHeatList period directions t (f+g) = realHeatList period directions t f + realHeatList period directions t g by
            induction directions with
            | nil => rfl
            | cons a tail ih => simp [realHeatList, ih, realLineHeat_add])]
        simp [map_cons, sum_cons, realHeatList]
        rw [add_comm ((tail.map ddf).sum)])] at h
    exact h

end EulerGaussianCylinderHeat
