module

public import Euler.TransversePacketIntervalForcing
public import Aesop.BuiltinRules
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

/-!
The joined inverse uses coercivity only on the actual history interval.
Its source Hessian need not satisfy a smallness condition on the full
history-plus-forward time interval.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set EulerSmoothLimit EulerLpCylinderTranslation EulerTransversePacketProvider
  EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The terminal coordinate of the actual local history, used as forward data. -/
def forwardInitial : InitialData P (D.tail τ hτ.le hτT) where
  value := (B.terminalInitial (G.initial τ hτ hτT.le)).value
  orbit := (B.terminalInitial (G.initial τ hτ hτT.le)).orbit
  mean_zero := (B.terminalInitial (G.initial τ hτ hτT.le)).mean_zero

end EulerTransversePacketJoin
