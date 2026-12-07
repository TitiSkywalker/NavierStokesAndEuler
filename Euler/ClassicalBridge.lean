module

public import Euler.SolutionDefinitions
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.String.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public meta import Euler.SolutionDefinitions
public meta import Aesop.BuiltinRules
public meta import Init.Core
public meta import Init.Data.Function
public meta import Init.Data.Nat.Basic
public meta import Init.Data.String.Basic
public meta import Init.Data.Zero
public meta import Init.Ext
public meta import Init.Grind.Cases
public meta import Init.Grind.Ext
public meta import Init.Grind.Tactics
public meta import Init.Notation
public meta import Init.Prelude
public meta import Init.SimpLemmas
public meta import Mathlib.Analysis.Calculus.ContDiff.Basic
public meta import Mathlib.Analysis.Calculus.ContDiff.Comp
public meta import Mathlib.Analysis.Calculus.ContDiff.Operations
public meta import Mathlib.Tactic.ENatToNat
public meta import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-! Ordinary spatial smoothness, finite energy, and the pointwise time equation
follow from the independent Comparator solution class. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3
open scoped ContDiff Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

theorem velocity_contDiff (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (v · t) := by
  exact h.velocity_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x => ⟨mem_univ x, ht⟩)

theorem pressure_contDiff (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (p · t) := by
  exact h.pressure_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x => ⟨mem_univ x, ht⟩)

theorem velocity_memLp (t : ℝ) (ht : 0 ≤ t) : MemLp (v · t) 2 volume := by
  exact (memLp_norm_iff (h.velocity_contDiff t ht).continuous.aestronglyMeasurable).mp
    (h.integrable t ht)

theorem pointwise_euler (x : ℝ³) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (v x ·)
      (-fderiv ℝ (v · t) x (v x t) - gradient (p · t) x) t := by
  have hs : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
    h.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun r hr => ⟨mem_univ x, hr⟩)
  have hd : DifferentiableAt ℝ (v x ·) t :=
    (hs.differentiableOn (by simp) t ht.le).differentiableAt (Ici_mem_nhds ht)
  have he := h.euler x t ht.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he
  have he' : deriv (v x ·) t =
      -fderiv ℝ (v · t) x (v x t) - gradient (p · t) x := by
    simpa only [sub_eq_add_neg, add_comm] using eq_sub_of_add_eq he
  rw [← he']
  exact hd.hasDerivAt

end Euler.EulerExistenceAndSmoothnessR3
