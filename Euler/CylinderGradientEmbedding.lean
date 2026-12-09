module

public import Euler.CylinderSpatialEmbedding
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
public import Init.Prelude
public import Init.SimpLemmas
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import Euler.MeanSolenoidalSpace

@[expose] public section

/-! The actual constant-angle embedding preserves the closed gradient
spaces.  Compact ordinary scalar tests give compact cylinder scalar tests,
and the bounded embedding carries their closures into one another. -/

noncomputable section

namespace EulerCylinderSpatialEmbedding

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

def scalarLift (φ : Space → ℝ) : LiftDomain P → ℝ := fun z => φ z.1

theorem smul_embedding_gradient_mem κ (m : Space)
    g (hg : g ∈ EulerMeanSolenoidal.gradientSpace) :
    κ • embedding P g ∈ gradientSpace P κ m := by
  let L : EulerMeanSolenoidal.L2 →L[ℝ] LiftL2 P := κ • embedding P
  let K := (gradientSpace P κ m).comap L.toLinearMap
  exact ((Submodule.span ℝ EulerMeanSolenoidal.gradientGenerators).topologicalClosure_minimal
    (show Submodule.span ℝ EulerMeanSolenoidal.gradientGenerators ≤ K by
        apply Submodule.span_le.2
        rintro u ⟨φ,hφc,hφs,hu⟩
        change κ • embedding P u ∈ gradientSpace P κ m
        apply testGradient_mem P κ m
        refine ⟨scalarLift P φ,⟨(fun φ hφ ↦ show HasCompactSupport (scalarLift P φ) by
            apply HasCompactSupport.intro (hφ.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
            intro z hz
            change φ z.1 = 0
            exact image_eq_zero_of_notMem_tsupport (by simpa only [mem_prod,mem_univ,and_true] using hz)) φ hφc,(fun φ hφ z ↦ (hφ.comp (contDiff_const.add contDiff_fst) : ContDiff ℝ ∞ (localLift P (scalarLift P φ) z))) φ hφs⟩,?_⟩
        filter_upwards [Lp.coeFn_smul κ (embedding P u),lift_ae P u,
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
            (ν := (volume : Measure (AddCircle P)))).ae hu] with z hs hl hz
        change (κ • embedding P u) z = _
        rw [hs]
        change κ • embedding P u z = _
        rw [show embedding P u z = u z.1 from hl,hz,(fun κ m φ
          (hφ : ContDiff ℝ ∞ φ) z ↦ show liftedGradient P κ m (scalarLift P φ) z = κ • gradient φ z.1 by
            ext i
            change κ * (fderiv ℝ (localLift P (scalarLift P φ) z) 0) (EuclideanSpace.single i 1,0) +
              m i * (fderiv ℝ (localLift P (scalarLift P φ) z) 0) (0,1) = κ * gradient φ z.1 i
            rw [(show fderiv ℝ (localLift P (scalarLift P φ) z) 0 =
                (fderiv ℝ φ z.1).comp (fst ℝ Space ℝ) by convert! ((show HasFDerivAt φ (fderiv ℝ φ z.1) (z.1+(0 : LiftTangent).1) by simpa only [Prod.fst_zero,add_zero] using ((hφ.differentiable (by simp)) z.1).hasFDerivAt).comp (0 : LiftTangent) (hasFDerivAt_fst.const_add z.1 : HasFDerivAt (fun y => z.1+y.1) (fst ℝ Space ℝ) 0)).fderiv using 1),(fun φ (x : Space) i ↦ show gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) by
                simpa only [gradient,EuclideanSpace.inner_single_right,conj_trivial,one_mul] using (toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1) (y := fderiv ℝ φ x)))]
            change κ * fderiv ℝ φ z.1 (EuclideanSpace.single i 1) + m i * fderiv ℝ φ z.1 0 = _
            rw [map_zero,mul_zero,add_zero]) κ m φ hφs]) ((gradientSpace_closed P κ m).preimage L.continuous : IsClosed (K : Set EulerMeanSolenoidal.L2))) hg

end EulerCylinderSpatialEmbedding
