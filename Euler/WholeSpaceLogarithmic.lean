module

public import Euler.LogarithmicCutoffOptimization
public import Euler.WholeSpaceGaussianElliptic
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
open Real

@[expose] public section

/-! The actual whole-space logarithmic derivative estimate for a scalar
elliptic equation whose right-hand side is the derivative of bounded fields. -/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev
  EulerVectorCalculus Laplacian
open scoped ContDiff ENNReal RealInnerProductSpace Topology

def splitCost : ℝ := lowCost+middleCost+3

theorem splitCost_nonneg : 0 ≤ splitCost := by
  unfold splitCost
  linarith [lowCost_nonneg, middleCost_nonneg]

theorem splitCost_pos : 0 < splitCost := by
  unfold splitCost
  linarith [lowCost_nonneg, middleCost_nonneg]

/-- The bound is proved for the genuine derivative of A.  H only bounds
its actual third L² derivative tensor; the elliptic equation is literal. -/
theorem elliptic_derivative_logarithmic (A G J : SmoothL2Field ℝ) a b j
    (hΔ : ∀ y, Δ A.field y = partialDerivative G.field a y-partialDerivative J.field b y)
    W (hG : ∀ y, ‖G.field y‖ ≤ W) (hJ : ∀ y, ‖J.field y‖ ≤ W)
    H (hH : ‖A.jetLp 3‖ ≤ H) x :
    ‖partialDerivative A.field j x‖ ≤
      4*splitCost*(1+‖A.toLp‖+W*log (exp 1+H)) := by
  apply EulerLogarithmicCutoff.optimize _ splitCost ‖A.toLp‖ W H
    splitCost_nonneg (norm_nonneg _) ((norm_nonneg (A.jetLp 3)).trans hH : 0 ≤ H)
  intro ε hε hε1
  have hr : 0 ≤ ε^((1:ℝ)/4) := rpow_nonneg hε.le _
  calc
    _ ≤ lowCost*‖A.toLp‖+middleCost*W*(-log ε)+3*ε^((1:ℝ)/4)*‖A.jetLp 3‖ :=
      elliptic_derivative_split A G J a b j hΔ W hG hJ x hε hε1.le
    _ = lowCost*‖A.toLp‖+middleCost*(W*(-log ε))+3*(ε^((1:ℝ)/4)*‖A.jetLp 3‖) := by ring
    _ ≤ splitCost*‖A.toLp‖+splitCost*(W*(-log ε))+splitCost*(ε^((1:ℝ)/4)*H) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_right (show lowCost ≤ splitCost by unfold splitCost; linarith [middleCost_nonneg]) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (show middleCost ≤ splitCost by unfold splitCost; linarith [lowCost_nonneg]) (mul_nonneg ((norm_nonneg (G.field x)).trans (hG x) : 0 ≤ W) (neg_nonneg.2 (log_nonpos hε.le hε1.le) : 0 ≤ -log ε)))
      · exact mul_le_mul (show (3:ℝ) ≤ splitCost by unfold splitCost; linarith [lowCost_nonneg, middleCost_nonneg]) (mul_le_mul_of_nonneg_left hH hr)
          (mul_nonneg hr (norm_nonneg _)) splitCost_nonneg
    _ = _ := by ring

end EulerWholeSpaceGaussian
