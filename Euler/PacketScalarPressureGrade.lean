module

public import Euler.PacketPrimaryGradeBounds
public import Euler.PacketScalarPressureGradient
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
public import Euler.PacketCylinderScalarGradientWeight
open EulerPacketPointJets

@[expose] public section

/-! Retain the actual scalar angular pressure in the quantitative grade
bounds. Its norm-one embedding supplies genuine vector-valued Sobolev
evaluation, without changing the radius or the time profile. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerCylinderScalarPrimitive
  EulerCylinderSmoothOrbit EulerPacketProfileRecursion EulerParameterWordGevrey
  EulerGevrey EulerContinuousTimeWeight EulerCylinderSobolev
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (raw : ScalarField)
  (p : C(Icc (0 : ℝ) T,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ,
    raw (t,(x,θ)) = scalarPointField P p hp t (x,(θ : AddCircle P)))

theorem scalarEmbeddingField_normalized_bound hT
    g hg
    q R A d
    (hb : ∀ n, block standardDirection q
      (pathTranslate P · (normalize g hg p)) n 0 ≤ A*majorant R d n) :
    ((scalarEmbeddingField raw p hp he).normalized hT g hg).WordBound q R A d := by
  intro n
  change block standardDirection q
    (pathTranslate P · (normalize g hg (pathMap P scalarEmbed p))) n 0 ≤ _
  rw [(show normalize g hg (pathMap P scalarEmbed p) =
      pathMap P scalarEmbed (normalize g hg p) by
      apply ContinuousMap.ext
      intro t
      apply ((map P scalarEmbed).map_smul _ _).symm)]
  simpa [scalarEmbed_norm,one_mul] using (pathMap_block_bound P standardDirection q scalarEmbed (normalize g hg p)
      (scalarWeightedOrbit p hp (reciprocal g hg)) n 0).trans
    (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg scalarEmbed))

theorem angularGradientField_normalized_bound hT
    g hg
    m (hm : ‖m‖ ≤ 1) {q d} {R A} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ((scalarEmbeddingField raw p hp he).normalized hT g hg).WordBound q R A d) :
    ((EulerPacketPressure.angularGradientField P raw p hp he m).normalized hT g hg).WordBound
      q R A (d+1) := by
  let L := (toSpanSingleton ℝ m).comp scalarProject
  apply (((hb.normalized_derivative hT 0).map L).mono_amplitude hR (by simpa [one_mul] using mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans (by simpa [norm_toSpanSingleton,scalarProject_norm,mul_one]) : ‖L‖ ≤ 1) hA)).of_path_eq
  apply ContinuousMap.ext
  intro t
  apply ((map P L).map_smul _ _).symm

end EulerPacketCylinderField

namespace EulerTransversePacketJoin

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerTransversePacketProvider
  EulerPacketCylinderField EulerCylinderScalarPrimitive EulerLpCylinderTranslation
  EulerPacketProfileRecursion EulerParameterWordGevrey EulerGevrey
  EulerPacketShiftArithmetic
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {raw : VectorField}

def scalarField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (G : Forcing P D raw) :
    Field P D.T (fun z => scalarEmbed (scalar τ hτ hτT B G z)) :=
  scalarEmbeddingField (scalar τ hτ hτT B G) (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) (scalar_eq_pointField τ hτ hτT B G)

theorem Budget.scalar_grade_bound_pred (L : Budget D τ hτ hτT B (Fin 4) 6)
    N (W : GradeGuards (P := P) L N)
    (G : Forcing P D raw) (F : Field P D.T raw) c hc
    p (hp : 2 ≤ p)
    (hforce : (F.normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highForceShift p)) :
    ((scalarField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highShift p-1) := by
  exact ((scalarEmbeddingField_normalized_bound _ _ _ _ D.T_pos.le L.fullProfile L.fullProfile_pos
      6 L.R _ _ (L.pressure_bound N G c hc.le (highForceShift p) (show (G.forcingField.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
      6 L.R c (highForceShift p) by
          exact (show (F.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
              6 L.R c (highForceShift p) by simpa [mul_one] using (hforce.unscale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc)).transfer _)) : ((scalarField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.pressureAmplitude (P := P) N*c) (highForceShift p+3)).scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
    L.radius_bounds.1 (L.pressureAmplitude_nonneg N) (show L.pressureAmplitude (P := P) N ≤ L.R by
        have hn := L.pressureAmplitude_nonneg (P := P) N
        linarith [W.pressureGradient]) (by
      simp [highForceShift,highShift]
      omega)

def angularField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (G : Forcing P D raw) :
    Field P D.T (fun z => (pressureJet (scalar τ hτ hτT B G) z).2
      angleDirection • D.m₀) :=
  EulerPacketPressure.angularGradientField P (scalar τ hτ hτT B G) (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) (scalar_eq_pointField τ hτ hτT B G) D.m₀

theorem Budget.angular_grade_bound (L : Budget D τ hτ hτT B (Fin 4) 6)
    N (W : GradeGuards (P := P) L N)
    (G : Forcing P D raw) (F : Field P D.T raw) c hc
    p (hp : 2 ≤ p)
    (hforce : (F.normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highForceShift p)) :
    ((angularField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highShift p) := by
  simpa [angularField,Field.normalized_path,
    show highShift p-1+1=highShift p by unfold highShift; omega] using (angularGradientField_normalized_bound _ _ _ _ D.T_pos.le
        (c • L.fullProfile) (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)
        D.m₀ D.m₀_unit.le (zero_le_one.trans L.radius_bounds.1) zero_le_one
        (L.scalar_grade_bound_pred N W G F c hc p hp hforce))

end EulerTransversePacketJoin

namespace EulerTransversePacketPrimary

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerTransversePacketProvider
  EulerPacketCylinderField EulerCylinderScalarPrimitive EulerLpCylinderTranslation
  EulerPacketProfileRecursion EulerParameterWordGevrey EulerGevrey
  EulerPacketShiftArithmetic EulerCylinderSobolev
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}

def scalarField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D) :
    Field P D.T (fun z => scalarEmbed (scalar τ hτ hτT B Y z)) :=
  scalarEmbeddingField (scalar τ hτ hτT B Y) (pressurePath τ hτ hτT B Y)
    (pressurePath_orbit τ hτ hτT B Y) (scalar_eq_pointField τ hτ hτT B Y)

theorem Budget.scalar_grade_bound_pred
    {L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6}
    H (N : EulerTransversePacketJoin.NormalBudget D 6 L.R) C
    (W : GradeGuards (P := P) H N C)
    (Y : InitialData P D) α hα
    (hYb : ∀ n, block standardDirection 6
      (translate P · (Y.value : CylinderL2 P U)) n 0 ≤ (α*C)*majorant L.R 0 n) :
    ((scalarField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1-1) := by
  have hA := mul_nonneg (H.pressureAmplitude_nonneg (P := P) N) W.terminal_nonneg
  exact ((show ((scalarField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.pressureAmplitude (P := P) N*C)*α) 3 by
      apply scalarEmbeddingField_normalized_bound _ _ _ _ D.T_pos.le L.fullProfile L.fullProfile_pos
      intro n
      simpa [Nat.zero_add,mul_assoc,mul_left_comm] using
        H.pressure_bound N Y (α*C) (mul_nonneg hα.le W.terminal_nonneg) 0 hYb n).scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
    L.radius_bounds.1 hA (show H.pressureAmplitude (P := P) N*C ≤ L.R by linarith [W.pressureGradient]) (by norm_num [highShift])

def angularField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D) :
    Field P D.T (fun z => (pressureJet (scalar τ hτ hτT B Y) z).2
      angleDirection • D.m₀) :=
  EulerPacketPressure.angularGradientField P (scalar τ hτ hτT B Y) (pressurePath τ hτ hτT B Y)
    (pressurePath_orbit τ hτ hτT B Y) (scalar_eq_pointField τ hτ hτT B Y) D.m₀

theorem Budget.angular_grade_bound
    {L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6}
    H (N : EulerTransversePacketJoin.NormalBudget D 6 L.R) C
    (W : GradeGuards (P := P) H N C)
    (Y : InitialData P D) α hα
    (hYb : ∀ n, block standardDirection 6
      (translate P · (Y.value : CylinderL2 P U)) n 0 ≤ (α*C)*majorant L.R 0 n) :
    ((angularField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) := (angularGradientField_normalized_bound _ _ _ _ D.T_pos.le
      (α • L.fullProfile) (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)
      D.m₀ D.m₀_unit.le (zero_le_one.trans L.radius_bounds.1) zero_le_one
      (H.scalar_grade_bound_pred N C W Y α hα hYb))

end EulerTransversePacketPrimary
