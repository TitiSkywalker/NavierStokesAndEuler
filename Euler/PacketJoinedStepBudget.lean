module

public import Euler.PacketMeanGradeBounds
public import Euler.PacketJoinedGradeBounds
public import Euler.TransversePacketJoinedProvider
public import Euler.PacketBudgetTimeChange
public import Euler.PacketForcingBounds
public import Aesop.BuiltinRules
public import Init.Coe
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
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
open EulerTransversePacketJoin

@[expose] public section

/-! One complete quantitative recursion step, using the actual mean and joined transverse solvers. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic EulerParameterWordGevrey

theorem joinedStep
    {P} [Fact (0 < P)] M
    {U} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D : EulerTransversePacketProvider.Data U) hTime
    τ hτ hτT
    B
    (L : Budget D τ hτ hτT B (Fin 4) 6)
    N
    (W : Budget.GradeGuards (P := P) L N)
    (LM : EulerMeanPacketProvider.Budget M 6 L.R)
    (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
    {O} (C : CoefficientData P M.T O) (BC : CoefficientBudget C)
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
    (hhigh : O.highSolve = highSolve (P := P) τ hτ hτT B)
    (hcorrector : O.curlCorrector = D.curlCorrector P)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
    S
    {p} {a} (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i))
    (hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) S L.R i)
    (hc₀ : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ))) = 0)
    (c : ℝ) (hc : 0 < c)
    (hprofile : timeProfileChange (S.high p) hTime = c • L.fullProfile)
    (H : ProfileRegularity P M.T M.T_pos.le D.support (step O p a)) :
    ProfileBudget H S L.R p := by
  let F := ProfileRegularity.prefixFields G
  let V := G (p-1) (by omega)
  have hV := hG (p-1) (by omega) (by omega)
  have BF : PrefixBound F M.T_pos.le S L.R := {
    high := fun i hi hi1 => (hG i hi hi1).high
    mean := fun i hi hi2 => (hG i hi (by omega)).mean
    corrector := fun i hi hi1 => (hG i hi hi1).corrector
  }
  have hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)) := fun i hi => (G i hi).mean_angle
  let MF := F.meanForce C (by omega) M.T_pos V.correctorDerivative V.corrector_time V.pressure
  let hm : Nonempty (EulerMeanPacketProvider.Forcing M (meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) V.correctorDerivative V.corrector_time V.pressure⟩
  let GM := Classical.choice hm
  have hF : O.meanSolve (meanForce O p a) = (GM.vector,GM.scalar) := by
    rw [hmean,EulerMeanPacketProvider.meanSolve_of_admissible M _ hm]
  let newMean : Field P M.T (meanResult O p a).1 := (GM.vectorCylinderField P).congr
    (fun t x θ => by change (O.meanSolve (meanForce O p a)).1 _ = _; rw [hF])
  have hE := LM.grade_bounds WM S GM MF p hp (BF.meanForce_bound hp M.T_pos V.correctorDerivative V.corrector_time V.pressure BC
      hV.correctorDerivative hV.pressure L.radius_bounds.1 hRc hcost hc₀ hB₁ hA hB : (MF.normalized M.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 L.R 1 (meanForceShift p))
  let HF := F.highForce C hp M.T_pos V.correctorDerivative V.corrector_time V.pressure newMean
  let hh : Nonempty (EulerTransversePacketProvider.Forcing P D (highForce O p a)) :=
    ⟨F.highForcing M D hTime C hp V.correctorDerivative V.corrector_time V.pressure hmean
      (ProfileRegularity.prefixLocality G) V.pressure_zero⟩
  let GH := Classical.choice hh
  let hg := smul_profile_pos L.fullProfile L.fullProfile_pos c hc
  have hj := L.grade_bounds N W GH (HF.changeTime hTime) c hc p hp ((BF.highForce_bound hp M.T_pos V.correctorDerivative V.corrector_time V.pressure BC
        hV.correctorDerivative hV.pressure L.radius_bounds.1 hRc hcost hc₀ hB₁ hA hB newMean (hE.1.of_path_eq _ rfl : (newMean.normalized M.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 L.R 1 (meanShift p)) : (HF.normalized M.T_pos.le (S.high p) (S.high_pos p)).WordBound
      6 L.R 1 (highForceShift p)).normalized_changeTime M.T_pos.le (S.high p) (S.high_pos p) hTime D.T_pos.le
      (c • L.fullProfile) hg hprofile : ((HF.changeTime hTime).normalized D.T_pos.le (c • L.fullProfile) hg).WordBound
      6 L.R 1 (highForceShift p))
  have hH : timeProfileChange (c • L.fullProfile) hTime.symm = S.high p := by
    rw [← hprofile,timeProfileChange_roundtrip]
  have hC : O.highSolve (highForce O p a) =
      (vector τ hτ hτT B GH,scalar τ hτ hτT B GH) := by
    rw [hhigh]
    exact highSolve_eq τ hτ hτT B GH
  have hJ : (step O p a).high =
      vector τ hτ hτT B GH := congrArg Prod.fst hC
  have hK : (step O p a).mean = GM.vector := congrArg Prod.fst hF
  have hD : (step O p a).corrector =
      D.curlCorrector P (vector τ hτ hτT B GH) := by
    change O.curlCorrector (O.highSolve (highForce O p a)).1 = _
    rw [hcorrector,hC]
  let hN : Field P M.T (step O p a).high :=
    ((vectorField τ hτ hτT B GH).changeTime hTime.symm).congr
      (fun t x θ => congrFun hJ (t,(x,θ)))
  let meanBase : Field P M.T (step O p a).mean :=
    (GM.vectorCylinderField P).congr (fun t x θ => congrFun hK (t,(x,θ)))
  let correctorBase : Field P M.T (step O p a).corrector :=
    ((correctorField τ hτ hτT B GH).changeTime hTime.symm).congr
      (fun t x θ => congrFun hD (t,(x,θ)))
  have hL : TimeDerivative M.T_pos.le hN
      ((vectorDerivativeField τ hτ hτT B GH).changeTime hTime.symm) :=
    (vectorField τ hτ hτT B GH).changeTime_derivative
      (vectorDerivativeField τ hτ hτT B GH) hTime.symm D.T_pos.le M.T_pos.le
      (vectorField_time τ hτ hτT B GH)
  have hM : TimeDerivative M.T_pos.le meanBase (GM.vectorDerivativeCylinderField P) :=
    GM.vectorCylinderField_time P
  have hI : TimeDerivative M.T_pos.le correctorBase
      ((correctorDerivativeField τ hτ hτT B GH).changeTime hTime.symm) :=
    (correctorField τ hτ hτT B GH).changeTime_derivative
      (correctorDerivativeField τ hτ hτT B GH) hTime.symm D.T_pos.le M.T_pos.le
      (correctorField_time τ hτ hτT B GH)
  exact {
    high := (hj.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
        hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hH).normalized_of_raw_eq H.high M.T_pos.le (S.high p) (S.high_pos p)
      (fun t x θ => congrFun hJ (t,(x,θ)))
    highDerivative := (hj.2.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
        hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hH).normalized_of_raw_eq H.highDerivative M.T_pos.le (S.high p) (S.high_pos p)
      (TimeDerivative.raw_eq (hT := M.T_pos) H.high_time hL)
    mean := hE.1.normalized_of_raw_eq H.mean M.T_pos.le (S.mean p) (S.mean_pos p)
      (fun t x θ => congrFun hK (t,(x,θ)))
    meanDerivative := hE.2.1.normalized_of_raw_eq H.meanDerivative M.T_pos.le (S.mean p) (S.mean_pos p)
      (TimeDerivative.raw_eq (hT := M.T_pos) H.mean_time hM)
    corrector := (hj.2.2.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
        hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hH).normalized_of_raw_eq H.corrector M.T_pos.le (S.high p) (S.high_pos p)
      (fun t x θ => congrFun hD (t,(x,θ)))
    correctorDerivative := (hj.2.2.2.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
        hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hH).normalized_of_raw_eq H.correctorDerivative M.T_pos.le (S.high p) (S.high_pos p)
      (TimeDerivative.raw_eq (hT := M.T_pos) H.corrector_time hI)
    pressure := (hj.2.2.2.2.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
        hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hH).normalized_of_raw_eq H.pressure M.T_pos.le (S.high p) (S.high_pos p)
      (fun t x θ => congrFun (congrArg pressureGradient (congrArg Prod.snd hC) : pressureGradient (step O p a).highPressure =
      pressureGradient (scalar τ hτ hτT B GH)) (t,(x,θ)))
  }

end EulerPacketCylinderField.ProfileBudget
