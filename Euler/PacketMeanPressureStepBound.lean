module

public import Euler.PacketJoinedStepBudget
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
open EulerMeanPacketProvider

@[expose] public section

/-! The actual recursive mean pressure retains the same grade estimate
as the mean velocity. This estimate was already proved by the source
solver but is not a field of the velocity-oriented ProfileBudget. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic EulerParameterWordGevrey

variable {P : ℝ} [Fact (0 < P)] (M : Data)
  {R : ℝ} (LM : Budget M 6 R)
  (WM : Budget.GradeGuards LM)
  {O : Operators} (C : CoefficientData P M.T O) (BC : CoefficientBudget C)
  (hmean : O.meanSolve=meanSolve M)
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
  (S : Scales (Icc (0 : ℝ) M.T)) {support : Set Space}
  {p : ℕ} {a : ℕ → Profile} (hp : 2 ≤ p)
  (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le support (a i))
  (hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hc₀ : (a 0).corrector=0) (hB₁ : (a 1).mean=0)
  (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
    inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ)))=0)

include WM BC hmean hRc hcost hp hG hc₀ hB₁ hA in
theorem meanPressure_step_exists :
    ∃ Q : Field P M.T (pressureGradient (step O p a).meanPressure),
      (Q.normalized M.T_pos.le (S.mean p) (S.mean_pos p)).WordBound 6 R 1 (meanShift p) := by
  let F := ProfileRegularity.prefixFields G
  let V := G (p-1) (by omega)
  have hV := hG (p-1) (by omega) (by omega)
  have BF : PrefixBound F M.T_pos.le S R := {
    high := fun i hi hi1 => (hG i hi hi1).high
    mean := fun i hi hi2 => (hG i hi (by omega)).mean
    corrector := fun i hi hi1 => (hG i hi hi1).corrector
  }
  let MF := F.meanForce C (by omega) M.T_pos V.correctorDerivative V.corrector_time V.pressure
  let hm : Nonempty (Forcing M (meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) V.correctorDerivative V.corrector_time V.pressure⟩
  let GM := Classical.choice hm
  let Q : Field P M.T (pressureGradient (step O p a).meanPressure) :=
    (GM.pressureGradientCylinderField P).congr
      (fun t x θ => congrFun (congrArg pressureGradient (congrArg Prod.snd (show O.meanSolve (meanForce O p a)=(GM.vector,GM.scalar) by rw [hmean,meanSolve_of_admissible M _ hm]) : (step O p a).meanPressure=GM.scalar)) (t,(x,θ)))
  refine ⟨Q,?_⟩
  exact (LM.grade_bounds WM S GM MF p hp (BF.meanForce_bound hp M.T_pos V.correctorDerivative V.corrector_time V.pressure BC
      hV.correctorDerivative hV.pressure LM.radius_bounds.1 hRc hcost hc₀ hB₁ hA (fun i hi => (G i hi).mean_angle : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      (a i).mean (t,(x,θ))=(a i).mean (t,(x,0))) : (MF.normalized M.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanForceShift p))).2.2.of_path_eq _ rfl

end EulerPacketCylinderField.ProfileBudget
