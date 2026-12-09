module

public import Init.ByCases
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-! Continuous families with a common compact spatial support give continuous paths in the
space of bounded continuous functions, equipped with the uniform norm. -/

open Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace EulerComparator
open scoped BoundedContinuousFunction

variable {A E V : Type*} [TopologicalSpace A] [TopologicalSpace E]
  [NormedAddCommGroup V]

/-- A continuous, compactly supported function, regarded as a bounded continuous function. -/
def boundedOfCompactSupport (f : E → V) (hf : Continuous f)
    (hs : HasCompactSupport f) : E →ᵇ V where
  toFun := f
  continuous_toFun := hf
  map_bounded' := Metric.isBounded_range_iff.1 (hs.isCompact_range hf).isBounded

@[simp] theorem boundedOfCompactSupport_apply (f : E → V) hf
    hs x : boundedOfCompactSupport f hf hs x = f x := rfl

/-- Uniformly compact spatial support upgrades joint continuity to continuity in the
bounded-continuous-function norm. No compactness assumption on the parameter space is needed. -/
theorem continuous_boundedOfCompactSupport
    (u : A × E → V) (hu : Continuous u) K (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x => u (t, x)) ⊆ K) :
    Continuous (fun t => boundedOfCompactSupport (fun x => u (t, x))
      (hu.comp (continuous_const.prodMk continuous_id))
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs t))) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨U, hU, hA⟩ := hK.mem_uniformity_of_prod
    (f := fun t x => u (t, x)) (s := univ) hu.continuousOn
    (mem_univ t) (Metric.dist_mem_uniformity hε2)
  rw [nhdsWithin_univ] at hU
  filter_upwards [hU] with s hsU
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.dist_le hε2.le).2
  intro x
  change dist (u (s, x)) (u (t, x)) ≤ ε / 2
  by_cases hx : x ∈ K
  · exact (hA s hsU x hx).le
  · have hsx : u (s, x) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y => u (s, y)) (fun h => hx (hs s h))
    simpa [hsx, (image_eq_zero_of_notMem_tsupport
        (f := fun y => u (t, y)) (fun h => hx (hs t h)) : u (t, x) = 0)] using hε2.le

/-- A continuous family with one common compact spatial support, bundled as a continuous
path of bounded continuous functions. -/
def compactSupportBoundedPath
    (u : A × E → V) (hu : Continuous u) (K : Set E) (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x => u (t, x)) ⊆ K) : C(A, E →ᵇ V) where
  toFun t := boundedOfCompactSupport (fun x => u (t, x))
    (hu.comp (continuous_const.prodMk continuous_id))
    (hK.of_isClosed_subset (isClosed_tsupport _) (hs t))
  continuous_toFun := continuous_boundedOfCompactSupport u hu K hK hs

@[simp] theorem compactSupportBoundedPath_apply
    (u : A × E → V) hu K hK
    hs t x :
    compactSupportBoundedPath u hu K hK hs t x = u (t, x) := rfl

end EulerComparator
