module

public import Euler.CylinderGradientEmbedding
public import Euler.PacketCoordinateResidual
public import Euler.PacketCylinderPressureLocality
public import Euler.PacketCylinderScalarGradient
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations

@[expose] public section

/-! A genuine compact scalar cylinder path supplies the actual lifted
pressure-gradient Field and belongs to the closed lifted gradient space. -/

noncomputable section

namespace EulerPacketPressure

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerPacketPointJets EulerPacketProfileRecursion EulerPacketCylinderField
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerCylinderScalarPrimitive
  EulerCylinderSmoothOrbit EulerCylinderConstantMap EulerCylinderSobolev
  EulerLiftedWeakDerivative EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ}

def rawGradient (κ : ℝ) (m : Space) (p : ScalarField) (z : Domain) : Space :=
  κ • pressureGradient p z + (pressureJet p z).2 angleDirection • m

variable (p : ScalarField) (q : C(Icc (0 : ℝ) T,CylinderL2 P ℝ))
  (hq : ContDiff ℝ ∞ (fun a => pathTranslate P a q))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ, p (t,(x,θ)) = scalarPointField P q hq t (x,(θ : AddCircle P)))

def angularGradientField (m : Space) :
    Field P T (fun z => (pressureJet p z).2 angleDirection • m) :=
  (((scalarEmbeddingField p q hq he).derivative 0).map
    ((toSpanSingleton ℝ m).comp scalarProject)).congr (fun t x θ => by
      have hd : fderiv ℝ (fun y => scalarEmbed (p (t,y))) (x,θ) =
          scalarEmbed.comp (fderiv ℝ (fun y => p (t,y)) (x,θ)) :=
        (scalarEmbed.hasFDerivAt.comp (x,θ)
          (((scalarRaw_smooth p q hq he t).differentiable (by simp)) (x,θ)).hasFDerivAt).fderiv
      simp [pressureJet_angle,hd,comp_apply,project_embed,toSpanSingleton_apply,
        standardDirection_zero])

def liftedGradientField (κ : ℝ) (m : Space) : Field P T (rawGradient κ m p) :=
  ((scalarGradientField p q hq he).smul κ).add (angularGradientField P p q hq he m)

include he in
theorem scalarPointField_compact S (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0)
    t : HasCompactSupport (scalarPointField P q hq t) := by
  apply HasCompactSupport.intro (hS.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro z hzs
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have hh := he t z.1 θ
  rw [hθ] at hh
  exact hh.symm.trans (hz t z.1 (show z.1 ∉ S by simpa [mem_prod,mem_univ,and_true] using hzs) θ)

theorem liftedGradientField_mem κ (m : Space) S (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0)
    t :
    (liftedGradientField P p q hq he κ m).path t ∈ gradientSpace P κ m := by
  apply testGradient_mem P κ m
  refine ⟨scalarPointField P q hq t,⟨scalarPointField_compact P p q hq he S hS hz t,
    scalarPointField_smooth P q hq t⟩,?_⟩
  let G := liftedGradientField P p q hq he κ m
  filter_upwards [pointField_ae P G.path G.orbit t] with z hG
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have hB := G.raw_eq t z.1 θ
  have hA := (fun κ m (p : ScalarField)
      φ t
      (he : ∀ x θ, p (t,(x,θ)) = φ (x,(θ : AddCircle P))) x θ ↦ show rawGradient κ m p (t,(x,θ)) = liftedGradient P κ m φ (x,(θ : AddCircle P)) by
      let A := fieldFDeriv P φ (x,(θ : AddCircle P))
      rw [rawGradient,pressureGradient_eq_spatialDual,pressureJet_angle,(show fderiv ℝ (fun y => p (t,y)) (x,θ) =
          fieldFDeriv P φ (x,(θ : AddCircle P)) by
          rw [(funext (fun y => he y.1 y.2) : (fun y => p (t,y)) =
              fun y => φ (y.1,(y.2 : AddCircle P))),coverField_fderiv])]
      ext i
      change κ*((toDual ℝ Space).symm (A.comp (inl ℝ Space ℝ))) i + A (0,1)*m i =
        κ*A (EuclideanSpace.single i 1,0)+m i*A (0,1)
      rw [(fun i ↦ show ((toDual ℝ Space).symm (A.comp (inl ℝ Space ℝ))) i =
          A (EuclideanSpace.single i 1,0) by
          simpa only [EuclideanSpace.inner_single_right,conj_trivial,one_mul,comp_apply,inl_apply] using (toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1)
              (y := A.comp (inl ℝ Space ℝ))))]
      ring) κ m p (scalarPointField P q hq t) t (he t) z.1 θ
  rw [hθ] at hB hA
  exact hG.trans (hB.symm.trans hA)

end EulerPacketPressure

namespace EulerPacketCoordinates

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketPressure
  EulerPacketCylinderField EulerPacketProfileRecursion EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderScalarPrimitive EulerPacketPointJets
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)
  (k : ℝ) (hk : k ≠ 0) (p : ScalarField)
  (q : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ))
  (hq : ContDiff ℝ ∞ (fun a => pathTranslate P a q))
  (he : ∀ (t : Icc (0 : ℝ) D.T) x θ, p (t,(x,θ)) = scalarPointField P q hq t (x,(θ : AddCircle P)))

end EulerPacketCoordinates
