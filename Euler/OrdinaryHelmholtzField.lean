module

public import Euler.OrdinarySobolevTower
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Euler.ContinuousTimeIntegral

@[expose] public section

/-! The genuine Helmholtz projection preserves ordinary smooth L²
fields and continuous paths of all their jets. Euler pressure and time
derivatives are recovered from velocity, not supplied as estimates. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerMeanOrdinaryLift EulerSmoothFieldSobolevTime
  EulerVolterraConvolution EulerLpFiniteTensor
open scoped ContDiff Topology

def solenoidalField (A : SmoothL2Field Space) : SmoothL2Field Space :=
  smoothL2Field (solenoidalProjection A.toLp) (solenoidal_orbit A)

@[simp] theorem solenoidalField_toLp A :
    (solenoidalField A).toLp=solenoidalProjection A.toLp := smoothL2Field_toLp _ _

theorem solenoidalField_word A {n} (w : Fin n → Fin 3) :
    (wordField (solenoidalField A) w).toLp=solenoidalProjection (wordField A w).toLp := by
  rw [word_toLp_eq_orbit,solenoidalField_toLp]
  exact (projection_word A w).symm

theorem solenoidalField_continuous {K} [TopologicalSpace K]
    (A : K → SmoothL2Field Space) (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) n :
    Continuous (fun t => (solenoidalField (A t)).jetLp n) := by
  simp_rw [(fun A n ↦ show A.jetLp n=tensorLpReassembly (volume : Measure Space) n
        (fun w => (wordField A w).toLp) by
      rw [← ordinaryTensorOperator_apply A n]
      unfold ordinaryTensorOperator
      simp only [comp_apply]
      congr 1
      funext w
      exact ordinaryWordOperator_apply A w),solenoidalField_word]
  apply (tensorLpReassembly (V := Space) (volume : Measure Space) n).continuous.comp
  apply continuous_pi
  intro w
  apply solenoidalProjection.continuous.comp
  exact ((ordinaryWordPath A hA w).continuous).congr (ordinaryWordPath_apply A hA w)

theorem advectionField_continuous {K} [TopologicalSpace K] [CompactSpace K]
    (A : K → SmoothL2Field Space) (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) n :
    Continuous (fun t => (advectionField (A t) (A t)).jetLp n) := by
  simp [(fun t ↦ show advectionField (A t) (A t)=EulerSmoothEulerEvolution.advection A hA t by
      apply field_ext
      funext x
      rw [advectionField_field,EulerSmoothEulerEvolution.advection_field])]
  exact EulerSmoothEulerEvolution.advection_jet_continuous A hA n

def pressureField (A : SmoothL2Field Space) : SmoothL2Field Space :=
  fieldSub (solenoidalField (advectionField A A)) (advectionField A A)

def projectedRhs (A : SmoothL2Field Space) : SmoothL2Field Space :=
  fieldNeg (solenoidalField (advectionField A A))

@[simp] theorem projectedRhs_toLp A :
    (projectedRhs A).toLp = -solenoidalProjection (advectionField A A).toLp := by
  simp only [projectedRhs, toLp_fieldNeg, solenoidalField_toLp]

@[simp] theorem pressureField_toLp A :
    (pressureField A).toLp = solenoidalProjection (advectionField A A).toLp-(advectionField A A).toLp := by
  simp only [pressureField, toLp_fieldSub, solenoidalField_toLp]

theorem pressureField_mem_gradient A : (pressureField A).toLp ∈ gradientSpace := by
  rw [pressureField_toLp,← neg_sub]
  exact gradientSpace.neg_mem (sub_solenoidalProjection_mem_gradient _)

theorem projectedRhs_field A x :
    (projectedRhs A).field x = -fderiv ℝ A.field x (A.field x)-(pressureField A).field x := by grind [projectedRhs, pressureField, fieldNeg_field, fieldSub_field, advectionField_field]

theorem pressureField_continuous {K} [TopologicalSpace K] [CompactSpace K]
    (A : K → SmoothL2Field Space) (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) n :
    Continuous (fun t => (pressureField (A t)).jetLp n) :=
  continuous_jet_fieldSub _ _ (solenoidalField_continuous _ (advectionField_continuous A hA))
    (advectionField_continuous A hA) n

theorem projectedRhs_continuous {K} [TopologicalSpace K] [CompactSpace K]
    (A : K → SmoothL2Field Space) (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) n :
    Continuous (fun t => (projectedRhs (A t)).jetLp n) :=
  continuous_jetLp_mapField _ _ (solenoidalField_continuous _ (advectionField_continuous A hA)) n

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

theorem velocityPath_extend (U : Evolution T hT) :
    extendPath T hT U.velocityPath = fun r => (U.velocity (projIcc 0 T hT r)).toLp :=
  funext (fun r => U.velocityPath_apply (projIcc 0 T hT r))

theorem velocityPath_hasDerivWithinAt (U : Evolution T hT) t :
    HasDerivWithinAt (extendPath T hT U.velocityPath) (U.derivative t).toLp (Icc (0 : ℝ) T) t := by
  rw [U.velocityPath_extend]
  simpa [wordField_zero] using (ordinaryWord_hasDerivWithinAt T hT U.velocity U.derivative U.velocity_continuous
      U.derivative_continuous (fun r hr x => by simpa [derivative_field] using U.time_law r hr x)
      (Fin.elim0 : Fin 0 → Fin 3) t)

theorem derivative_mem_solenoidal (U : Evolution T hT) (hpos : 0 < T) t :
    (U.derivative t).toLp ∈ solenoidalSpace := by
  have hu := U.velocityPath_hasDerivWithinAt t
  have hp := solenoidalProjection.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu
  simp [Function.comp_def] at hp
  rw [(show (fun r => solenoidalProjection (extendPath T hT U.velocityPath r))=
      extendPath T hT U.velocityPath by
      funext r
      simp only [U.velocityPath_extend]
      exact solenoidalSpace.starProjection_eq_self_iff.2 (U.solenoidal (projIcc 0 T hT r)))] at hp
  exact solenoidalSpace.starProjection_eq_self_iff.1 ((hp.derivWithin (uniqueDiffOn_Icc hpos t t.property)).symm.trans
      (hu.derivWithin (uniqueDiffOn_Icc hpos t t.property)))

theorem derivative_toLp_projected (U : Evolution T hT) (hpos : 0 < T) t :
    (U.derivative t).toLp = (projectedRhs (U.velocity t)).toLp := by
  have hd : solenoidalProjection (U.derivative t).toLp=(U.derivative t).toLp :=
    solenoidalSpace.starProjection_eq_self_iff.2 (U.derivative_mem_solenoidal hpos t)
  have he : (U.derivative t).toLp = -((advectionField (U.velocity t) (U.velocity t)).toLp+
      (U.pressureForce t).toLp) := by
    simp only [U.derivative_eq_eulerRhs, eulerRhs, toLp_fieldNeg, toLp_addField]
  simp only [he, map_neg, map_add, (solenoidalProjection_eq_zero_iff _).2 (U.gradient t), add_zero] at hd
  rw [projectedRhs_toLp]
  exact he.trans hd.symm

def projectedPath (U : Evolution T hT) : C(Icc (0 : ℝ) T,L2) :=
  fieldPath (fun t => projectedRhs (U.velocity t)) (projectedRhs_continuous U.velocity U.velocity_continuous)

theorem velocity_integral_equation (U : Evolution T hT) (hpos : 0 < T) :
    U.velocityPath = ContinuousMap.const (Icc (0 : ℝ) T) (U.velocityPath ⟨0,le_rfl,hT⟩)+
      EulerContinuousTimeIntegral.integral T hT U.projectedPath := by
  apply ContinuousMap.ext
  intro t
  simpa [extendPath,projIcc_of_mem hT t.property,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩),
    ContinuousMap.add_apply,ContinuousMap.const_apply] using (EulerContinuousTimeIntegral.eq_initial_add_integral T hT U.projectedPath
        (extendPath T hT U.velocityPath) (fun s ↦ show HasDerivWithinAt (extendPath T hT U.velocityPath)
          (U.projectedPath s) (Icc (0 : ℝ) T) s by
            simp only [show U.projectedPath s=(projectedRhs (U.velocity s)).toLp from rfl, ← U.derivative_toLp_projected hpos s]
            exact U.velocityPath_hasDerivWithinAt s) t)

end Evolution
end EulerOrdinarySobolev
