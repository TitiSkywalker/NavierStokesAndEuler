module
public import Euler.PacketCylinderField
public import Euler.AngleMeanZeroPrimitive
public import Euler.ClassicalPressureCurl
public import Euler.CylinderCoveringDerivative
public import Euler.FiniteGradeTriangular
public import Euler.H6NonlinearProduct
public import Euler.H6PressureConstants
public import Euler.H6PressureInverse
public import Euler.HilbertCoerciveGevrey
public import Euler.IsometricActionCalculus
public import Euler.LpCylinderOrbit
public import Euler.LpCylinderPaths
public import Euler.LpDerivativeMap
public import Euler.MeanBoundaryTranslation
public import Euler.MeanCoefficientPath
public import Euler.MeanCoefficientTime
public import Euler.MeanCutoffTaylor
public import Euler.OperatorGevreyCalculus
public import Euler.PacketSlicedResidual
public import Euler.ParameterSobolevLocal
public import Euler.ParameterWordLocal
public import Euler.ParameterWordProduct
public import Euler.PeriodicDerivativeMean
public import Euler.SobolevJointEvaluation
public import Euler.TimeH1OperatorProduct
public import Euler.TimeLpMap
public import Euler.TransverseVariationalOperator
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Tactic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Finite algebra on actual cylinder-path witnesses of raw packet fields. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerMetricTransport EulerPacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

/-- Recover a raw witness from an actual continuous representative of its L² path. -/
def ofLifted (p : C(Icc (0 : ℝ) T,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (f : Icc (0 : ℝ) T → LiftDomain P → Space) (hc : ∀ t, Continuous (f t))
    (hrep : ∀ t, (p t : LiftDomain P → Space) =ᵐ[liftMeasure P] f t)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = f t (x,(θ : AddCircle P))) :
    Field P T raw where
  path := p
  orbit := hp
  raw_eq t x θ := (he t x θ).trans (congrFun
    (Measure.eq_of_ae_eq ((hrep t).symm.trans (pointField_ae P p hp t))
      (hc t) (smoothField_continuous P _ (pointField_smooth P p hp t))) (x,(θ : AddCircle P)))

/-- Equality is needed only on the actual closed time interval. -/
def congr (G : Field P T raw)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) :
    Field P T raw' where
  path := G.path
  orbit := G.orbit
  raw_eq t x θ := (he t x θ).trans (G.raw_eq t x θ)

def zero (P T : ℝ) [Fact (0 < P)] : Field P T (0 : VectorField) :=
  ofLifted 0 (by simpa only [map_zero] using (contDiff_const :
      ContDiff ℝ ∞ (fun _ : LiftTangent => (0 : C(Icc (0 : ℝ) T,LiftL2 P)))))
    (fun _ _ => 0) (fun _ => continuous_const)
    (fun _ => Lp.coeFn_zero Space 2 (liftMeasure P)) (fun _ _ _ => rfl)

def add (G : Field P T raw) (H : Field P T raw') : Field P T (raw+raw') :=
  ofLifted (G.path+H.path) (by simpa only [map_add] using G.orbit.add H.orbit)
    (fun t x => pointField P G.path G.orbit t x+pointField P H.path H.orbit t x)
    (fun t => (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).add
      (smoothField_continuous P _ (pointField_smooth P H.path H.orbit t)))
    (fun t => by
      filter_upwards [Lp.coeFn_add (G.path t) (H.path t),pointField_ae P G.path G.orbit t,
        pointField_ae P H.path H.orbit t] with x ha hg hh
      exact ha.trans (congrArg₂ (·+·) hg hh))
    (fun t x θ => by simp only [Pi.add_apply,G.raw_eq,H.raw_eq])

def neg (G : Field P T raw) : Field P T (-raw) :=
  ofLifted (-G.path) (by simpa only [map_neg] using G.orbit.neg)
    (fun t x => -pointField P G.path G.orbit t x)
    (fun t => (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).neg)
    (fun t => by
      filter_upwards [Lp.coeFn_neg (G.path t),pointField_ae P G.path G.orbit t] with x hn hg
      exact hn.trans (congrArg Neg.neg hg))
    (fun t x θ => by simp only [Pi.neg_apply,G.raw_eq])

def sub (G : Field P T raw) (H : Field P T raw') : Field P T (raw-raw') :=
  (G.add H.neg).congr (fun t x θ => by simp only [sub_eq_add_neg])

def smul (G : Field P T raw) (c : ℝ) : Field P T (c • raw) :=
  ofLifted (c • G.path) (by simpa only [map_smul] using G.orbit.const_smul c)
    (fun t x => c • pointField P G.path G.orbit t x)
    (fun t => (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).const_smul c)
    (fun t => by
      filter_upwards [Lp.coeFn_smul c (G.path t),pointField_ae P G.path G.orbit t] with x hs hg
      exact hs.trans (congrArg (c • ·) hg))
    (fun t x θ => by simp only [Pi.smul_apply,G.raw_eq])

/-- Literal finite raw sums have a single actual continuous L² witness. -/
def finsetSum {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (G : ∀ i, Field P T (f i)) : Field P T (∑ i ∈ s, f i) :=
  ofLifted (∑ i ∈ s, (G i).path)
    (by simpa only [map_sum] using ContDiff.sum (fun i _ => (G i).orbit))
    (fun t x => ∑ i ∈ s, pointField P (G i).path (G i).orbit t x)
    (fun t => continuous_finsetSum s (fun i _ =>
      smoothField_continuous P _ (pointField_smooth P (G i).path (G i).orbit t)))
    (fun t => by
      have he : (∑ i ∈ s, (G i).path) t = ∑ i ∈ s, (G i).path t :=
        map_sum (ContinuousMap.evalCLM ℝ t) (fun i => (G i).path) s
      have hall : ∀ᵐ x ∂liftMeasure P, ∀ i ∈ s,
          (G i).path t x = pointField P (G i).path (G i).orbit t x :=
        (Filter.eventually_all_finset s).mpr (fun i _ => pointField_ae P (G i).path (G i).orbit t)
      filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => (G i).path t),hall] with x hs hg
      exact (congrArg (fun u : LiftL2 P => u x) he).trans
        (hs.trans (sum_congr rfl (fun i hi => hg i hi))))
    (fun t x θ => by
      rw [Finset.sum_apply]
      exact sum_congr rfl (fun i _ => (G i).raw_eq t x θ))

@[simp] theorem add_path (G : Field P T raw) (H : Field P T raw') :
    (G.add H).path = G.path+H.path := rfl

@[simp] theorem neg_path (G : Field P T raw) : (G.neg).path = -G.path := rfl

@[simp] theorem smul_path (G : Field P T raw) (c : ℝ) : (G.smul c).path = c • G.path := rfl

end EulerPacketCylinderField.Field
