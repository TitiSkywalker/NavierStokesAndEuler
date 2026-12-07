module

public import Euler.PacketPrimaryGradeBounds
public import Euler.TransversePacketPrimaryRadius
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude

@[expose] public section

/-! The primary grade imposes only finitely many fixed lower bounds on the
external radius.  Enlarging it leaves the time profile and every source cost
unchanged, including the terminal amplitude before its scalar multiplier. -/

noncomputable section

namespace EulerTransversePacketPrimary.Budget

open EulerTransversePacketProvider

variable {P : ℝ}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6}
  (H : Budget L) (N : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (C : ℝ)

def gradeRadius : ℝ :=
  max L.R (max (H.commonCost*C) (max (H.correctorAmplitude (P := P) N*C)
    (max (H.correctorTimeAmplitude (P := P) N*C) (3*H.pressureAmplitude (P := P) N*C))))

theorem gradeRadius_bounds :
    L.R ≤ H.gradeRadius (P := P) N C ∧
    H.commonCost*C ≤ H.gradeRadius (P := P) N C ∧
    H.correctorAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C ∧
    H.correctorTimeAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C ∧
    3*H.pressureAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C := by
  unfold gradeRadius
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem gradeRadius_guards (hC : 0 ≤ C) (R' : ℝ)
    (hR : H.gradeRadius (P := P) N C ≤ R') :
    ∃ h : L.R ≤ R', GradeGuards (P := P) (H.enlargeRadius R' h)
      (N.enlargeRadius R' h) C := by
  have hb := H.gradeRadius_bounds (P := P) N C
  refine ⟨hb.1.trans hR, ?_⟩
  exact ⟨hC, hb.2.1.trans hR, hb.2.2.1.trans hR,
    hb.2.2.2.1.trans hR, hb.2.2.2.2.trans hR⟩

namespace GradeGuards

variable {H N C}

end GradeGuards
end EulerTransversePacketPrimary.Budget
