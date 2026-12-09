module

public import Euler.TimeLp
public import Aesop.BuiltinRules
public import Init.Coe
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
public import Init.Tactics
open Filter

@[expose] public section

/-! Exact bounded-map compatibility for the actual continuous-path to Bochner L² inclusion. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set EulerVolterraConvolution
open scoped Topology ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Applying a bounded spatial map commutes exactly with the genuine L² time embedding. -/
theorem pathLp_map T hT (A : E →L[ℝ] F) f :
    A.compLpL 2 (timeMeasure T) (pathLp T hT f) =
      pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) := by aesop

/-- The limiting restriction equality identifies genuine pointwise fields almost everywhere in time. -/
theorem limit_restriction_ae T hT (A : E →L[ℝ] F)
    (f : ℕ → C(Icc (0 : ℝ) T, E)) g U
    (hf : Tendsto (fun n => pathLp T hT (f n)) atTop (𝓝 U))
    (hg : Tendsto (fun n => A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n))
      atTop (𝓝 g)) :
    (fun t => A (U t)) =ᵐ[timeMeasure T] extendPath T hT g := by
  have hA := A.coeFn_compLpL U
  rw [((show A.compLpL 2 (timeMeasure T) U = pathLp T hT g by
      have hA := (A.compLpL 2 (timeMeasure T)).continuous.continuousAt.tendsto.comp hf
      change Tendsto (fun n => A.compLpL 2 (timeMeasure T) (pathLp T hT (f n))) atTop _ at hA
      simp only [(funext (fun n => pathLp_map T hT A (f n)) : (fun n => A.compLpL 2 (timeMeasure T) (pathLp T hT (f n))) = fun n => pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n)))] at hA
      exact tendsto_nhds_unique hA (pathLp_tendsto T hT _ g hg)))] at hA
  exact hA.symm.trans (pathLp_ae T hT g)

end EulerTimeLp
