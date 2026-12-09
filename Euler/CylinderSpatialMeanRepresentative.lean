module

public import Euler.CylinderAngleAverageRepresentative
public import Euler.CylinderSpatialMean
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The bounded cylinder-to-space operator is the literal angular integral on smooth fields. -/

noncomputable section

namespace EulerCylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderSpatialEmbedding EulerCylinderAngleAverage
  EulerCylinderSobolevSpace EulerSobolevPointEvaluation

variable (P : ℝ) [Fact (0 < P)]

def rawMean (f : LiftDomain P → Space) (y : Space) : Space :=
  P⁻¹ • (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P)))

variable (u : SobolevSpace P 3) (f : LiftDomain P → Space) (hf : Continuous f)
  (hrep : (value P u : LiftDomain P → Space) =ᵐ[liftMeasure P] f)

include hf hrep

theorem rawMean_continuous : Continuous (rawMean P f) := by
  rw [(show rawMean P f = fun y => representative P (sobolevAverage P 3 u) (y,0) by
      funext y
      exact (pointEvaluation_average_mean P u f hf hrep y 0).symm)]
  exact (representative_continuous P (sobolevAverage P 3 u)).comp
    (continuous_id.prodMk continuous_const)

theorem average_ae_rawMean :
    (average P (value P u) : LiftDomain P → Space) =ᵐ[liftMeasure P] fun z => rawMean P f z.1 := by
  filter_upwards [representative_ae P (sobolevAverage P 3 u)] with z hz
  exact hz.trans ((fun z ↦ show representative P (sobolevAverage P 3 u) z = rawMean P f z.1 by
      obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
      rw [(show z=(z.1,(θ : AddCircle P)) by
          apply Prod.ext
          · rfl
          · exact hθ.symm)]
      exact pointEvaluation_average_mean P u f hf hrep z.1 θ) z)

theorem rawMean_memLp : MemLp (rawMean P f) 2 (volume : Measure Space) := by
  apply (fun {V : Type} [NormedAddCommGroup V]
      (g : Space → V) (hg : Continuous g)
      hgl ↦ show MemLp g 2 (volume : Measure Space) by
      have hm : MemLp g 2 (Measure.map (Prod.fst : LiftDomain P → Space) (liftMeasure P)) :=
        (memLp_map_measure_iff hg.aestronglyMeasurable measurable_fst.aemeasurable).2 hgl
      change MemLp g 2 (Measure.map Prod.fst
        ((volume : Measure Space).prod (volume : Measure (AddCircle P)))) at hm
      rw [Measure.map_fst_prod, AddCircle.measure_univ] at hm
      have hP : ENNReal.ofReal P ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (Fact.out : 0 < P))
      simpa [smul_smul, ENNReal.inv_mul_cancel hP ENNReal.ofReal_ne_top, one_smul] using (hm.smul_measure (c := (ENNReal.ofReal P)⁻¹) (ENNReal.inv_ne_top.2 hP))) (rawMean P f) (rawMean_continuous P u f hf hrep)
  exact (memLp_congr_ae (average_ae_rawMean P u f hf hrep)).1 (Lp.memLp (average P (value P u)))

/-- The actual ordinary-space L² mean has the normalized integral as its representative. -/
theorem mean_ae_rawMean :
    (mean P (value P u) : Space → Space) =ᵐ[volume] rawMean P f := by
  let v : SpatialL2 Space := (rawMean_memLp P u f hf hrep).toLp (rawMean P f)
  have hv : (v : Space → Space) =ᵐ[volume] rawMean P f :=
    (rawMean_memLp P u f hf hrep).coeFn_toLp
  rw [(show mean P (value P u) = v by
      rw [← mean_average P (value P u), ← (show embedding P v = average P (value P u) by
          apply Lp.ext
          filter_upwards [lift_ae P v,
            (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
              (ν := (volume : Measure (AddCircle P)))).ae hv,
            average_ae_rawMean P u f hf hrep] with z hl hm ha
          exact hl.trans (hm.trans ha.symm)), mean_embedding])]
  exact hv

end EulerCylinderSpatialMean
