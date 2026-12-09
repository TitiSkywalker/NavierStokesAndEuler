module

public import Euler.CylinderClassicalSolenoidal
public import Euler.MeanClassicalConstraints
public import Euler.CylinderSpatialEmbedding
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! A genuine smooth ordinary solenoidal L² field remains solenoidal on the periodic cylinder. -/

noncomputable section

namespace EulerMeanCylinderSolenoidal

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerMeanSolenoidal EulerVectorCalculus
  EulerCylinderSpatialEmbedding EulerCylinderClassicalSolenoidal EulerMeanSmoothRepresentative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

omit [Fact (0 < P)] in
theorem lift_classical_divergence κ (m : Space) f
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, divergence f x = 0) z :
    (∑ i, (fieldDerivative P (coordinateDirection κ m i)
      (fun x => f x.1) z) i) = 0 := by
  simp_rw [(fun f hf
      a z ↦ show fieldDerivative P a (fun x => f x.1) z = fderiv ℝ f z.1 a.1 by
      change (fderiv ℝ (fun h => f (z.1+h.1)) 0) a = _
      simpa only [Function.comp_def,Prod.fst_zero,add_zero,
        comp_apply,coe_fst'] using (congrArg (fun L => L a) ((hf.differentiable (by simp) (z.1+(0 : LiftTangent).1)).hasFDerivAt.comp
            (0 : LiftTangent) ((hasFDerivAt_fst : HasFDerivAt (Prod.fst : LiftTangent → Space)
                (fst ℝ Space ℝ) 0).const_add z.1 : HasFDerivAt (fun h => z.1+h.1)
              (fst ℝ Space ℝ) 0)).fderiv)) f hf]
  change (∑ i, (fderiv ℝ f z.1 (κ • EuclideanSpace.single i 1)) i) = 0
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [← divergence_eq_coordinate_sum,hd,mul_zero]

theorem embedding_representative (u : L2) f
    (hrep : (u : Space → Space) =ᵐ[volume] f) :
    (embedding P u : LiftDomain P → Space) =ᵐ[liftMeasure P] fun z => f z.1 := by
  filter_upwards [lift_ae P u,
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure (AddCircle P)))).ae hrep] with z hl hr
  exact hl.trans hr

end EulerMeanCylinderSolenoidal
