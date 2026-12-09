module

public import NavierStokes.PhysicalResidualNaturality
public import NavierStokes.BaseStressClasses
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.BaseContextAssembly
open Real

@[expose] public section

/-!
# The actual slow base on a coarsest common integer cover

The physical base, virtual stress, dyadic band and small parameter stay fixed.
Only the integer cover used in the graph operators changes. The forward
real-lift map is the genuine integer covering matrix, with its actual norm.
-/

noncomputable section

namespace NavierStokes.CommonBaseContext

open Set Function Filter WeightedClasses
open scoped ContDiff Topology BigOperators

abbrev Plane := BaseContextAssembly.Plane
abbrev Point := BaseContextAssembly.Point
/-- Scalar hypotheses on the chosen common index, including every low band. -/
structure IndexBounds (h : ℝ) (index : ℕ → ℕ) (K : ℕ) : Prop where
  le_native : ∀ n, index n ≤ ChartScales.nativeIndex h n
  gap_le : ∀ n, ChartScales.nativeIndex h n - index n ≤ K

noncomputable def radialFrequency (h : ℝ) (index : ℕ → ℕ) (n : ℕ) : ℝ :=
  ChartScales.Lambda ^ index n * ChartScales.Q n ^ (ChartScales.radialExponent h / 2)

noncomputable def fastCoefficient (h : ℝ) (index : ℕ → ℕ) (n : ℕ) : ℝ :=
  ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h)

noncomputable def reconstruction (h : ℝ) (index : ℕ → ℕ) (a b : ℝ) (hab : a < b) :
    CorrectionState.ReconstructionData where
  exponent := ChartScales.radialExponent h
  inner := a
  outer := b
  inner_lt_outer := hab
  frequency := radialFrequency h index
  radialDirection := TorusInverse.vector .radial

noncomputable def operators (h : ℝ) (index : ℕ → ℕ) (a b : ℝ) (hab : a < b) :
    MeanIncrementBounds.Operators Point :=
  CorrectionState.graphOperators (reconstruction h index a b hab) (ChartScales.epsilon h)
    (fastCoefficient h index) ((0,1),0) ((1,0),0) (TorusInverse.vector .temporal)

theorem operators_match_physical h index a b hab n :
    PhysicalResidualTZ.MatchesAtTZ (operators h index a b hab)
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (index n)) n := by
  constructor <;> rfl

theorem operator_bounds {h} hh (U : LocalSignedRequest.SlowRegion (2*h))
    {index} (hi : ∀ n, index n ≤ ChartScales.nativeIndex h n)
    {a b cL cR} ha hab hcL hcR :
    MeanIncrementBounds.OperatorBounds (BaseContextAssembly.movingStrip hh U a b cL cR ha hcL hcR)
      (operators h index a b hab) ChartScales.kappa := by
  have hn := BaseContextAssembly.operator_bounds hh U ha hab hcL hcR
  refine ⟨hn.epsilon_eq, hn.radialProfile, hn.invRadius, ?_, ?_, hn.kappa_nonneg, hn.weight_le_one⟩
  have radialFrequency_pos (h : ℝ) (index : ℕ → ℕ) (n : ℕ) : 0 < radialFrequency h index n := mul_pos (pow_pos ChartScales.Lambda_pos _) (rpow_pos_of_pos (ChartScales.Q_pos n) _)
  · obtain ⟨C, hC, p, hp⟩ := hn.radialFrequency
    refine ⟨C, hC, p, fun n => ?_⟩
    apply le_trans _ (hp n)
    change ‖radialFrequency h index n‖ ≤ ‖ChartScales.radialCoefficient h n‖
    rw [norm_eq_abs, norm_eq_abs, abs_of_pos (radialFrequency_pos h index n),
      abs_of_pos (ChartScales.radialCoefficient_pos h n)]
    exact (fun {i j : ℕ → ℕ} {n : ℕ} hij ↦ ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [ChartScales.Lambda_two_lt]) hij)
        (rpow_nonneg (ChartScales.Q_pos n).le _)) : radialFrequency h i n ≤ radialFrequency h j n)) (hi n)
  have fastCoefficient_pos (h : ℝ) (index : ℕ → ℕ) (n : ℕ) : 0 < fastCoefficient h index n := mul_pos (pow_pos ChartScales.Tg_pos _) (rpow_pos_of_pos (ChartScales.Q_pos n) _)
  · obtain ⟨C, hC, p, hp⟩ := hn.fastCoefficient
    refine ⟨C, hC, p, fun n => ?_⟩
    apply le_trans _ (hp n)
    change ‖fastCoefficient h index n‖ ≤ ‖ChartScales.timeCoefficient h n‖
    rw [norm_eq_abs, norm_eq_abs, abs_of_pos (fastCoefficient_pos h index n),
      abs_of_pos (ChartScales.timeCoefficient_pos h n)]
    exact (fun {i j : ℕ → ℕ} {n : ℕ} hij ↦ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ChartScales.Tg_one_lt.le hij)
        (rpow_nonneg (ChartScales.Q_pos n).le _) : fastCoefficient h i n ≤ fastCoefficient h j n)) (hi n)

section Cover

/-- The forward integer covering on the full free auxiliary lift. -/
noncomputable def coverLift (k : ℕ) : Point ≃L[ℝ] Point :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ Plane).prodCongr (CommonCoverSolve.coverPower k))

@[simp] theorem coverLift_apply k x :
    coverLift k x = (x.1, (x.2.1, CommonCoverSolve.coverPower k x.2.2)) := rfl

@[simp] theorem coverLift_slow k x :
    BaseContextAssembly.slowCoordinates (coverLift k x) = BaseContextAssembly.slowCoordinates x := rfl

@[simp] theorem coverLift_eR k : coverLift k (1,(0,0)) = (1,(0,0)) := by
  simp [coverLift_apply, map_zero]

@[simp] theorem coverLift_eZ k : coverLift k (0,((0,1),0)) = (0,((0,1),0)) := by
  simp [coverLift_apply, map_zero]

@[simp] theorem coverLift_eT k : coverLift k (0,((1,0),0)) = (0,((1,0),0)) := by
  simp [coverLift_apply, map_zero]

theorem coverPower_radial k :
    CommonCoverSolve.coverPower k (TorusInverse.vector .radial) =
      ChartScales.Lambda ^ k • TorusInverse.vector .radial := by
  rw [CommonCoverSolve.coverPower_apply]
  exact PhysicalGraphBounds.cover_pow_radialDirection k

theorem coverPower_temporal k :
    CommonCoverSolve.coverPower k (TorusInverse.vector .temporal) =
      ChartScales.Tg ^ k • TorusInverse.vector .temporal := by
  rw [CommonCoverSolve.coverPower_apply]
  exact PhysicalGraphBounds.cover_pow_timeDirection k

end Cover

section CoverClass

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
  (U : LocalSignedRequest.SlowRegion (2*F.data.h))

@[simp] theorem coverLift_mem k x :
    coverLift k x ∈ (BaseContextAssembly.nativeStrip W U).domain ↔
      x ∈ (BaseContextAssembly.nativeStrip W U).domain := Iff.rfl

@[simp] theorem coverLift_delta k x :
    (BaseContextAssembly.nativeStrip W U).delta (coverLift k x) =
      (BaseContextAssembly.nativeStrip W U).delta x := rfl

@[simp] theorem coverLift_zeta k x :
    (BaseContextAssembly.nativeStrip W U).zeta (coverLift k x) =
      (BaseContextAssembly.nativeStrip W U).zeta x := rfl

@[simp] theorem coverLift_growth k n x :
    (BaseContextAssembly.nativeStrip W U).growth n (coverLift k x) =
      (BaseContextAssembly.nativeStrip W U).growth n x := rfl

end CoverClass

section ActualContext

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B : ℕ)

/-- Same actual base and stress; only the graph's integer index changes. -/
noncomputable def context (index : ℕ → ℕ) : CorrectionState.Context Point :=
  { BaseContextAssembly.nativeContext H v upper B with
    operators := operators F.data.h index (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)
      (PrimaryTargetBounds.radii_ordered W) }

@[simp] theorem context_base index :
    (context H v upper B index).base = (BaseContextAssembly.nativeContext H v upper B).base := rfl

@[simp] theorem context_virtualTheta index :
    (context H v upper B index).virtualTheta = (BaseContextAssembly.nativeContext H v upper B).virtualTheta := rfl

@[simp] theorem context_virtualAxial index :
    (context H v upper B index).virtualAxial = (BaseContextAssembly.nativeContext H v upper B).virtualAxial := rfl

theorem context_operator_bounds U
    {index} (hi : ∀ n, index n ≤ ChartScales.nativeIndex F.data.h n) :
    MeanIncrementBounds.OperatorBounds (BaseContextAssembly.nativeStrip W U)
      (context H v upper B index).operators ChartScales.kappa :=
  operator_bounds F.data.h_pos.le U hi (PrimaryTargetBounds.leftRadius_pos W)
    (PrimaryTargetBounds.radii_ordered W) (div_pos (FinalSlowBase.edgeExponent_pos W) (by norm_num)) zero_lt_one

theorem context_base_bounds U index :
    MeanIncrementBounds.BaseBounds (BaseContextAssembly.nativeStrip W U) (context H v upper B index).base := by simp [BaseContextAssembly.native_base_bounds]

theorem context_base_smooth (U : LocalSignedRequest.SlowRegion (2 * F.data.h)) index :
    MeanIncrementBounds.SmoothTriple (LocalRankDefect.positiveDomain U.carrier) (context H v upper B index).base := by simp [BaseContextAssembly.native_base_smooth]

theorem context_operators_local (U : Set Plane) index :
    LocalRankDefect.LocalOperators U (context H v upper B index).operators := by
  have hn := BaseContextAssembly.native_operators_local H v upper B U
  exact ⟨hn.radius_eq, hn.radialProfile⟩

theorem context_isSlow (U : Set Plane) index :
    LocalRankDefect.IsSlowOn U (context H v upper B index).base.radial ∧
    LocalRankDefect.IsSlowOn U (context H v upper B index).base.angular ∧
    LocalRankDefect.IsSlowOn U (context H v upper B index).base.axial := by simp [BaseContextAssembly.native_radial_isSlow, BaseContextAssembly.native_angular_isSlow, BaseContextAssembly.native_axial_isSlow]

theorem context_matches_physical index n :
    PhysicalResidualTZ.MatchesAtTZ (context H v upper B index).operators
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) F.data.h (index n)) n :=
  operators_match_physical _ _ _ _ _ _

theorem context_radial_physical index n x :
    (context H v upper B index).base.radial n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      FinalSlowBase.velocity H v upper B (BaseContextAssembly.physicalPoint F.data.h n x) 0 := rfl

theorem context_angular_physical index n {x}
    (hT : 0 < x.2.1.1) (hR : 0 < x.1) :
    (context H v upper B index).base.angular n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      FinalSlowBase.velocity H v upper B (BaseContextAssembly.physicalPoint F.data.h n x) 1 :=
  BaseContextAssembly.angularBase_physical H v upper B n hT hR

theorem context_axial_physical index n {x} (hT : 0 < x.2.1.1) :
    (context H v upper B index).base.axial n x = ChartScales.Q n ^ CoordinateAlgebra.A F.data.h *
      FinalSlowBase.velocity H v upper B (BaseContextAssembly.physicalPoint F.data.h n x) 2 :=
  BaseContextAssembly.axialBase_physical H v upper B n hT

theorem context_stress_properties (U : LocalSignedRequest.SlowRegion (2 * F.data.h))
    index n :
    ContDiffOn ℝ ∞ (fun x => ((context H v upper B index).virtualTheta n x,
      (context H v upper B index).virtualAxial n x)) (PhysicalMeanDomain.slowDomain U.carrier) ∧
    PhysicalMeanDomain.PeriodicOn U.carrier ((context H v upper B index).virtualTheta n) ∧
    PhysicalMeanDomain.PeriodicOn U.carrier ((context H v upper B index).virtualAxial n) ∧
    LocalSignedRequest.MovingSupport (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)
      (2 * F.data.h) U.carrier ((context H v upper B index).virtualTheta n) ∧
    LocalSignedRequest.MovingSupport (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)
      (2 * F.data.h) U.carrier ((context H v upper B index).virtualAxial n) := by simp [BaseContextAssembly.native_stress_properties]

theorem context_stress_classes (hcone : LeadingStressWeights.FullTrueCone v)
    U index :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1 (context H v upper B index).virtualTheta ∧
    MeanClass (BaseContextAssembly.nativeStrip W U) 1 (context H v upper B index).virtualAxial :=
  BaseStressClasses.virtualStress_components H v hcone upper B U

theorem context_higher_stress_classes U index :
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x => (context H v upper B index).virtualTheta n x -
        (BaseContextAssembly.leadingVirtualStress H v n x).1) ∧
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x => (context H v upper B index).virtualAxial n x -
        (BaseContextAssembly.leadingVirtualStress H v n x).2) :=
  BaseStressClasses.higherStress_components H v upper B U

end ActualContext

end NavierStokes.CommonBaseContext
