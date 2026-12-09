module

public import Euler.CylinderHeatEquation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.List.OfFn
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
open Fin

@[expose] public section

/-! Exact identification of the Gaussian cylinder generator with the actual strong-jet Laplacian. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerMetricHeatEnergy
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every existing strong Sobolev jet is transported by the genuine heat operator. -/
def cylinderHeatJet {q : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection q f) (v : ℝ≥0) :
    SpatialJet period standardDirection q (cylinderHeat period v f) :=
  EulerPressureJetIdentities.SpatialJet.map (cylinderHeat period v)
    (fun a f => (cylinderHeat_translation period v a f).symm) J

/-- The actual heat operator commutes with the true strong-jet Laplacian. -/
theorem cylinderHeatJet_laplacian {f} (J : SpatialJet period standardDirection 2 f) v :
    jetLaplacian period (cylinderHeatJet period J v) = cylinderHeat period v (jetLaplacian period J) := by
  have cylinderHeatJet_word {q n : ℕ} {f : LiftL2 period}
      (J : SpatialJet period standardDirection q f) (v : ℝ≥0) (w : Fin n → Fin 4) :
      (cylinderHeatJet period J v).word w = cylinderHeat period v (J.word w) := EulerPressureJetIdentities.SpatialJet.map_word J (cylinderHeat period v) _ w
  simp [jetLaplacian, cylinderHeatJet_word, map_sum]

/-- Real-time extension of the cylinder heat semigroup. -/
def realCylinderHeat (t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period := cylinderHeat period t.toNNReal

/-- The actual cylinder heat generator at positive variance is one half of the Laplacian. -/
theorem realCylinderHeat_generator_pos {f} (J : SpatialJet period standardDirection 2 f)
    {t} (ht : 0 < t) :
    HasDerivAt (realCylinderHeat period · f)
      ((1/2 : ℝ) • realCylinderHeat period t (jetLaplacian period J)) t := by
  let df : Fin 4 → LiftL2 period := fun i => J.word (fun _ : Fin 1 => i)
  let ddf : Fin 4 → LiftL2 period := fun i => J.word (fun _ : Fin 2 => i)
  have realCylinderHeat_apply (t : ℝ) (f : LiftL2 period) :
      realCylinderHeat period t f = realHeatList period cylinderDirections t f := (realHeatList_eq_toNNReal period cylinderDirections t f).symm
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn, realCylinderHeat_apply,
    cylinderDirections, jetLaplacian] using (realHeatList_generator_pos period (List.ofFn (fun i => i)) standardDirection f df ddf
        (fun i _ => (fun i ↦ show HasDerivAt (lineOrbit period (standardDirection i) f) (df i) 0 by
            have h := J.word_hasDerivAt (show 0 < 2 by omega) elim0 i
            rw [(show cons i elim0 = (fun _ => i) by
                funext j
                fin_cases j
                rfl), SpatialJet.word_zero] at h
            exact h) i) (fun i _ => (fun i ↦ show HasDerivAt (lineOrbit period (standardDirection i) (df i)) (ddf i) 0 by
            have h := J.word_hasDerivAt (show 1 < 2 by omega) (fun _ => i) i
            rw [(show cons i (fun _ => i) = (fun _ => i) by
                funext j
                fin_cases j <;> rfl)] at h
            exact h) i) ht)

/-- The actual cylinder heat generator at zero variance is a right Laplacian derivative. -/
theorem realCylinderHeat_generator_zero {f} (J : SpatialJet period standardDirection 2 f) :
    HasDerivWithinAt (realCylinderHeat period · f)
      ((1/2 : ℝ) • jetLaplacian period J) (Set.Ici 0) 0 := by
  have hc : Continuous (fun t => realCylinderHeat period t (jetLaplacian period J)) :=
    (cylinderHeat_continuous period _).comp continuous_real_toNNReal
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
    (fun t ht => (realCylinderHeat_generator_pos period J ht).differentiableAt.differentiableWithinAt)
    (((cylinderHeat_continuous period f).comp continuous_real_toNNReal).continuousAt.continuousWithinAt)
    self_mem_nhdsWithin
  apply (show Filter.Tendsto ((1/2 : ℝ) • realCylinderHeat period · (jetLaplacian period J))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1/2 : ℝ) • jetLaplacian period J)) by
      simpa [Pi.smul_def, realCylinderHeat, Real.toNNReal_zero, cylinderHeat_zero] using (((hc.const_smul (1/2 : ℝ)).continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (realCylinderHeat_generator_pos period J ht).deriv.symm

/-- Variance2νt is the genuine viscosity-ν heat evolution. -/
def viscousCylinderHeat (ν t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period := realCylinderHeat period (2*ν*t)

/-- The constructed heat evolution solves u_t=νΔu, with the actual strong spatial Laplacian. -/
theorem viscousCylinderHeat_equation {f} (J : SpatialJet period standardDirection 2 f)
    {ν t} (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (viscousCylinderHeat period ν · f)
      (ν • jetLaplacian period (cylinderHeatJet period J (2*ν*t).toNNReal)) t := by
  have h := (realCylinderHeat_generator_pos period J (show 0 < 2*ν*t by positivity)).scomp t
    ((hasDerivAt_id t).const_mul (2*ν))
  simp only [mul_one] at h
  change HasDerivAt (viscousCylinderHeat period ν · f)
    ((2*ν) • ((1/2 : ℝ) • realCylinderHeat period (2*ν*t) (jetLaplacian period J))) t at h
  rw [smul_smul, show (2*ν)*(1/2 : ℝ)=ν by ring] at h
  rw [cylinderHeatJet_laplacian]
  exact h

end EulerGaussianCylinderHeat
