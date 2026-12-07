module

public import Euler.PacketInitialSmoothLimit
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.String.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public meta import Euler.PacketInitialSmoothLimit
public meta import Aesop.BuiltinRules
public meta import Init.Core
public meta import Init.Data.Nat.Basic
public meta import Init.Data.String.Basic
public meta import Init.Data.Zero
public meta import Init.Grind.Cases
public meta import Init.Grind.Tactics
public meta import Init.Notation
public meta import Init.Prelude

@[expose] public section

/-! Initial-data convergence for the very same correction witnesses used
in the exact packets. No correction is chosen again for this conclusion. -/

noncomputable section

namespace EulerPacketInitial

open Set Filter Finset EulerSmoothLimit EulerPhysicalL2Scaling EulerAllOrderDriftCorrection
  EulerPacketTerminalDatum EulerPacketSourceFrequency EulerPacketSourceScaleChoice
  EulerPacketSourceScaleSequence EulerPacketUniformFrequencyScales EulerLpTranslation
open scoped Topology

namespace Input

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (A : Input U)

abbrev correctionBudget (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k) :=
  Budget period A.data.T_pos
    (initializedCorrectionData A.meanData A.data rfl A.historyTime A.history_pos A.history_lt A.history
      A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha A.agreement (truncation k) hn k hk)

def exactInitial (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k) (Q : A.correctionBudget k hk hn) :
    Space → Space :=
  scale A.parent.ell
    (initializedExactPhysicalVelocity A.meanData A.data rfl A.historyTime A.history_pos A.history_lt
      A.history A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha A.agreement
      (truncation k) hn k hk Q ⟨0,le_rfl,A.data.T_pos.le⟩ id)

theorem exactInitial_eq (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k) (Q : A.correctionBudget k hk hn) :
    A.exactInitial k hk hn Q=A.high k+A.mean k := A.sameQ_initial k hk hn Q

end Input

variable {U : ℕ → Type} [∀ n, NormedAddCommGroup (U n)] [∀ n, InnerProductSpace ℝ (U n)]
  [∀ n, CompleteSpace (U n)] (A : ∀ n, Input (U n)) (J : ℕ) (X : ℝ)
  (hk : ∀ n, 4 ≤ frequency J X n) (hn : ∀ n, 1 ≤ truncation (frequency J X n))
  (Q : ∀ n, (A n).correctionBudget (frequency J X n) (hk n) (hn n))

variable (hJ : 2 ≤ J) (C c : ℝ) (hC : 0 < C) (hc : 0 ≤ c)
  (p q : ℕ) (hX : 1 ≤ X)
  (hparameter : ∀ n, (A n).parameterSize ≤ parameterEnvelope J C c p q X n)
  (hscale : ∀ n, (A n).parent.ell=supportScale J X n)
  (hσ : ∀ n, (A n).frame.sigma*scaleSequence J X n ≤ 2)
  (hfrequency : ∀ n, (A n).frequencyGuard (frequency J X n))

local notation "V" => initialLimit A J hJ C c hC hc p q X hX hparameter hscale hσ hk hfrequency

end EulerPacketInitial
