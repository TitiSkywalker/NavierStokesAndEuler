module

public import NavierStokes.ConstructedSlowBase
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import NavierStokes.BaseExterior
open intervalIntegral

@[expose] public section

/-!
# Exact exterior of the repaired modulated slow base

The pressure constant is obtained from the restored integral of the squared
regular swirl and the unchanged axis pressure.  Exterior equality of the
swirl alone would not determine this constant.

The scheme interface records the actual extended coefficient formulas.  It
allows any seed cutoff with the same order-zero profile and outer radius,
including the entrance-aligned scheme.
-/

namespace NavierStokes.ModulatedExterior

noncomputable section

open Set Filter MeasureTheory
open ProblemStatement SimilarityProfile SlowBorelBase BaseExterior
open GlobalSlowProfiles AssembledSlowBase
open scoped Topology ContDiff

section IntegralAnchors

/-- An actual primitive equality propagates through an unchanged tail. -/
theorem integral_equal_after {f g : ℝ → ℝ} {B X}
    (hB : 0 ≤ B) (hX : B ≤ X)
    (hf : ContinuousOn f (Icc 0 X)) (hg : ContinuousOn g (Icc 0 X))
    (hanchor : (∫ r in (0 : ℝ)..B, f r) = ∫ r in (0 : ℝ)..B, g r)
    (htail : EqOn f g (Icc B X)) :
    (∫ r in (0 : ℝ)..X, f r) = ∫ r in (0 : ℝ)..X, g r := by
  rw [← integral_add_adjacent_intervals ((hf.mono (Icc_subset_Icc le_rfl hX)).intervalIntegrable_of_Icc (μ := volume) hB) ((hf.mono (Icc_subset_Icc hB le_rfl)).intervalIntegrable_of_Icc (μ := volume) hX),
    ← integral_add_adjacent_intervals ((hg.mono (Icc_subset_Icc le_rfl hX)).intervalIntegrable_of_Icc (μ := volume) hB) ((hg.mono (Icc_subset_Icc hB le_rfl)).intervalIntegrable_of_Icc (μ := volume) hX), hanchor, (show (∫ r in B..X, f r) = ∫ r in B..X, g r by
        apply integral_congr
        intro r hr
        rw [uIcc_of_le hX] at hr
        exact htail hr)]

end IntegralAnchors

section FiniteModification

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {D : ProfileHistories.RadialDomain} (Q : ProfileHistories.Profiles D)
    {S : Set ℝ} {lo hi : ℝ} (M : FiniteModification W Q S lo hi)

/-- The additional finite row needed to retain the canonical pressure
constant.  The existing finite-modification certificate already retains mass. -/
def RestoredSquaredSwirl : Prop := ∀ eta ∈ S,
  ProfileHistories.primitive (Q.f · ^ 2) (nominalOuterX W, eta) =
    ProfileHistories.primitive (W.profiles.f · ^ 2) (nominalOuterX W, eta)

include M

theorem modified_fields_after {X eta} (hX : nominalOuterX W ≤ X) (heta : eta ∈ S) :
    Q.f (X, eta) = W.profiles.f (X, eta) ∧ Q.U (X, eta) = W.profiles.U (X, eta) :=
  M.fields (X, eta) ((nominalOuterX_pos W).le.trans hX) heta
    (Or.inr ((modification_before_outer W Q M).le.trans hX))

/-- The restored mass at one radius is propagated by actual integration. -/
theorem modified_mass_after {X eta} (hX : nominalOuterX W ≤ X) (heta : eta ∈ S) :
    Q.M (X, eta) = W.profiles.M (X, eta) := by
  apply integral_equal_after (nominalOuterX_pos W).le hX
    (Q.U_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => M.halfPlane r hr.1 eta heta))
    (W.profiles.U_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => modified_original_domain W Q M r hr.1 eta heta))
    (M.mass eta heta)
  exact fun r hr => (modified_fields_after W Q M hr.1 heta).2

theorem modified_pressure_after (henergy : RestoredSquaredSwirl W Q (S := S))
    {X eta} (hX : nominalOuterX W ≤ X) (heta : eta ∈ S) :
    Q.pressure (X, eta) = W.profiles.pressure (X, eta) := by
  apply (fun {D D' : ProfileHistories.RadialDomain}
      (P : ProfileHistories.Profiles D) (Q : ProfileHistories.Profiles D')
      {B X eta : ℝ} (hB : 0 ≤ B) (hX : B ≤ X)
      (hP : ∀ r ∈ Icc 0 X, (r, eta) ∈ D.carrier)
      (hQ : ∀ r ∈ Icc 0 X, (r, eta) ∈ D'.carrier)
      (h0 : P.pressure0 = Q.pressure0)
      (hA : ProfileHistories.primitive (P.f · ^ 2) (B, eta) =
        ProfileHistories.primitive (Q.f · ^ 2) (B, eta))
      (hC : ∀ r ∈ Icc B X, P.f (r, eta) = Q.f (r, eta)) ↦ show P.pressure (X, eta) = Q.pressure (X, eta) by
      have he := integral_equal_after hB hX
        ((P.f_smooth.pow 2).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn hP)
        ((Q.f_smooth.pow 2).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn hQ)
        hA (fun r hr => congrArg (fun u => u ^ 2) (hC r hr))
      change (∫ r in (0 : ℝ)..X, P.f (r, eta) ^ 2) =
        ∫ r in (0 : ℝ)..X, Q.f (r, eta) ^ 2 at he
      change P.pressure0 eta + (∫ r in (0 : ℝ)..X, P.f (r, eta) ^ 2) =
        Q.pressure0 eta + (∫ r in (0 : ℝ)..X, Q.f (r, eta) ^ 2)
      rw [h0, he]) Q W.profiles (nominalOuterX_pos W).le hX
    (fun r hr => M.halfPlane r hr.1 eta heta)
    (fun r hr => modified_original_domain W Q M r hr.1 eta heta)
    M.pressure0 (henergy eta heta)
  exact fun r hr => (modified_fields_after W Q M hr.1 heta).1

end FiniteModification

section SchemeRealization

/-- Literal scalar coefficient formulas.  No support or residual assertion
is part of this interface, and the inner cutoff is unrestricted. -/
structure RealizesScheme {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    (hI : Icc (-1 : ℝ) 1 ⊆ S) (d : Coefficients) : Prop where
  phi : d.phi = fun n => extendedCoefficient s hI n 0
  axial : d.axial = fun n => extendedCoefficient s hI n 1
  pressure : d.pressure = fun n => extendedCoefficient s hI n 3

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {D : ProfileHistories.RadialDomain} (Q : ProfileHistories.Profiles D)
    {S : Set ℝ} {lo hi : ℝ} (M : FiniteModification W Q S lo hi)
    {s : Scheme S F.data.h W.axis.normalization} {d : Coefficients}
    (hd : RealizesScheme s M.contains d)
    (hbase : s.base = (modifiedScheme W Q M).base)
    (houter : s.B = nominalOuterRadius W)

include hd hbase in
theorem realized_zero_fields {p} (hX : 0 ≤ p.1) (heta : |p.2| ≤ 1) :
    d.phi 0 p = W.axis.normalization * Q.f p ∧ d.axial 0 p = Q.U p ∧
      d.pressure 0 p = Q.pressure p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hd.phi]
    apply (extendedCoefficient_eq s M.contains 0 0 hX heta).trans
    change xProfile (profiles s 0).phi p = _
    rw [profiles_zero, hbase]
    exact baseFields_phi (modifiedDomain W Q M) W.axis.normalization Q M.halfPlane hX
  · rw [hd.axial]
    apply (extendedCoefficient_eq s M.contains 0 1 hX heta).trans
    change xProfile (profiles s 0).axial p = _
    rw [profiles_zero, hbase]
    exact baseFields_axial (modifiedDomain W Q M) W.axis.normalization Q M.halfPlane hX
  · rw [hd.pressure]
    apply (extendedCoefficient_eq s M.contains 0 3 hX heta).trans
    change xProfile (profiles s 0).pressure p = _
    rw [profiles_zero, hbase]
    exact baseFields_pressure (modifiedDomain W Q M) W.axis.normalization Q M.halfPlane hX

include hd houter in
theorem realized_positive_exterior {n} (hn : 0 < n) {p}
    (hX : nominalOuterX W ≤ p.1) :
    d.phi n p = 0 ∧ d.axial n p = 0 ∧ d.pressure n p = 0 := by grind [nominalOuterRadius_square, hd.phi, hd.axial, hd.pressure, extendedCoefficient_zero_exterior]

include hd hbase houter

theorem realized_axial_zero_all n {p}
    (hX : nominalOuterX W ≤ p.1) (heta : |p.2| ≤ 1) : d.axial n p = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(realized_zero_fields W Q M hd hbase ((nominalOuterX_pos W).le.trans hX) heta).2.1]
    exact ((modified_fields_after W Q M hX (M.contains (abs_le.1 heta))).2).trans
      (nominal_exterior_base W hX heta).1
  · exact (realized_positive_exterior W Q M hd houter hn hX).2.1

theorem realized_primitive_zero_all n {p : Inner}
    (hX : nominalOuterX W ≤ p.1) (heta : |p.2| ≤ 1) :
    ProfileHistories.primitive (d.axial n) p = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : 0 ≤ p.1 := (nominalOuterX_pos W).le.trans hX
    change (∫ r in (0 : ℝ)..p.1, d.axial 0 (r, p.2)) = 0
    rw [integral_congr (show EqOn (fun r => d.axial 0 (r, p.2)) (fun r => Q.U (r, p.2)) (uIcc 0 p.1) by
        intro r hr
        rw [uIcc_of_le hp0] at hr
        exact (realized_zero_fields W Q M hd hbase (p := (r, p.2)) hr.1 heta).2.1)]
    exact (modified_mass_after W Q M hX (M.contains (abs_le.1 heta))).trans
      (nominal_exterior_base W hX heta).2
  · rw [hd.axial]
    apply extended_axial_primitive_zero s M.contains hn _ heta
    rwa [houter, nominalOuterRadius_square]

/-- All coefficient support and stream-mass identities are derived from
the actual repaired scheme.  The inner cutoff is absent from the premises. -/
theorem realized_exterior_coefficients : ExteriorCoefficients d (nominalExteriorRadius W) := by
  constructor
  · intro n p hp hA
    exact realized_axial_zero_all W Q M hd hbase houter n
      ((nominalExteriorRadius_ge_outer W).trans hp.le) (abs_le.2 hA)
  · intro n p hp hA
    exact realized_primitive_zero_all W Q M hd hbase houter n
      ((nominalExteriorRadius_ge_outer W).trans hp.le) (abs_le.2 hA)
  · intro n hn p hp _
    exact (realized_positive_exterior W Q M hd houter hn
      ((nominalExteriorRadius_ge_outer W).trans hp.le)).1
  · intro n hn p hp _
    exact (realized_positive_exterior W Q M hd houter hn
      ((nominalExteriorRadius_ge_outer W).trans hp.le)).2.2

omit houter in
theorem realized_angular_pure_heat {p}
    (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingAngular F.data.h W.axis.normalization d p =
      heatCoefficient (nominalHeatNormalization W) F.data.h p := by
  have hx : nominalOuterX W ≤ X F.data.h p := (nominalExteriorRadius_ge_outer W).trans hp.2.le
  have hx0 : 0 ≤ X F.data.h p := (nominalOuterX_pos W).le.trans hx
  have he := physical_eta_mem F.data.h_pos F.data.h_lt_half hp.1
  have hf := (modified_fields_after W Q M hx (M.contains he)).1
  change Q.f (inner F.data.h p) = W.f (inner F.data.h p) at hf
  exact (show leadingAngular F.data.h W.axis.normalization d p =
      leadingAngular F.data.h W.axis.normalization (nominalCoefficients W) p by
      unfold leadingAngular pullback
      rw [((realized_zero_fields W Q M hd hbase (p := inner F.data.h p) hx0 (abs_le.2 he)).1), ((nominalCoefficients_zero_fields W (p := inner F.data.h p) hx0 (abs_le.2 he)).1), hf]).trans (nominal_angular_pure_heat W hp)

omit houter in
theorem realized_pressure_pure_heat (henergy : RestoredSquaredSwirl W Q (S := S))
    {p} (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingPressure F.data.h d p = heatPressure (nominalHeatNormalization W) F.data.h p := by
  have hx : nominalOuterX W ≤ X F.data.h p := (nominalExteriorRadius_ge_outer W).trans hp.2.le
  have hx0 : 0 ≤ X F.data.h p := (nominalOuterX_pos W).le.trans hx
  have he := physical_eta_mem F.data.h_pos F.data.h_lt_half hp.1
  have hpq := modified_pressure_after W Q M henergy hx (M.contains he)
  change Q.pressure (inner F.data.h p) = W.Pi (inner F.data.h p) at hpq
  exact (show leadingPressure F.data.h d p = leadingPressure F.data.h (nominalCoefficients W) p by
      unfold leadingPressure pullback
      rw [((realized_zero_fields W Q M hd hbase (p := inner F.data.h p) hx0 (abs_le.2 he)).2.2), ((nominalCoefficients_zero_fields W (p := inner F.data.h p) hx0 (abs_le.2 he)).2.2), hpq]).trans (nominal_pressure_pure_heat W hp)

theorem realized_base_eq_heat (hds : SmoothCoefficients d)
    (henergy : RestoredSquaredSwirl W Q (S := S)) {a} (ha : StrictMono a) :
    EqOn (baseVelocity a F.data.h W.axis.normalization d)
      (heatVelocity (nominalHeatNormalization W) F.data.h)
      (cartesianExterior F.data.h (nominalExteriorRadius W)) ∧
    EqOn (basePressure a F.data.h W.axis.normalization d)
      (heatPressureField (nominalHeatNormalization W) F.data.h)
      (cartesianExterior F.data.h (nominalExteriorRadius W)) :=
  exterior_base_eq_heat ha F.data.h_pos F.data.h_lt_half (nominalExteriorRadius_pos W).le hds
    (realized_exterior_coefficients W Q M hd hbase houter)
    (fun _ hp => realized_angular_pure_heat W Q M hd hbase hp)
    (fun _ hp => realized_pressure_pure_heat W Q M hd hbase henergy hp)

theorem realized_base_residual_zero (hds : SmoothCoefficients d)
    (henergy : RestoredSquaredSwirl W Q (S := S)) {a} (ha : StrictMono a)
    {z} (hz : z ∈ cartesianExterior F.data.h (nominalExteriorRadius W)) :
    navierStokesResidual (baseVelocity a F.data.h W.axis.normalization d)
      (basePressure a F.data.h W.axis.normalization d) z.1 z.2 = 0 :=
  exterior_base_residual_zero ha F.data.h_pos F.data.h_lt_half (nominalExteriorRadius_pos W).le hds
    (realized_exterior_coefficients W Q M hd hbase houter)
    (fun _ hp => realized_angular_pure_heat W Q M hd hbase hp)
    (fun _ hp => realized_pressure_pure_heat W Q M hd hbase henergy hp) hz

end SchemeRealization

section ActualModulation

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld)

/-- This finite anchor is derived from the actual solved modulation. -/
theorem actual_squared_swirl_restored : RestoredSquaredSwirl W v.profiles (S := v.slowParameters) := by
  intro eta hB
  apply (fun {D D' : ProfileHistories.RadialDomain}
      (P : ProfileHistories.Profiles D) (Q : ProfileHistories.Profiles D')
      (h0 : P.pressure0 = Q.pressure0) {p : ProfileHistories.Point}
      (hA : ModulatedHistories.profileRows P p = ModulatedHistories.profileRows Q p) ↦ show ProfileHistories.primitive (P.f · ^ 2) p =
        ProfileHistories.primitive (Q.f · ^ 2) p by
      have he := congrArg (· (4 : Fin 5)) hA
      change P.pressure0 p.2 + ProfileHistories.primitive (P.f · ^ 2) p =
        Q.pressure0 p.2 + ProfileHistories.primitive (Q.f · ^ 2) p at he
      rw [h0] at he
      exact add_left_cancel he) v.profiles W.profiles v.pressure0
  apply v.restored eta hB.1
  exact (ModulatedProfileAssembly.repairPatch_before_positive W).le.trans
    ((ReservedPatches.left_lt_right F W.controls.radius W.controls.radius_pos .positive).le.trans
      (nominalOuterX_gt_patch W).le)

end ActualModulation

section JointTerminalExtension

/-- A strict upper test for the actual positive root of the coordinate
equation.  It uses monotonicity only on the positive branch. -/
theorem coordinateQ_lt_of_forward_lt {a b} {p}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hp : 0 < p.1)
    (hf : p.1 < SimilarityCoordinates.forwardScalar a p.2 b) :
    SimilarityCoordinates.coordinateQ a p < b := by grind [SimilarityCoordinates.coordinateQ_spec, SimilarityCoordinates.forwardScalar_lt, not_lt_of_gt, ne_of_lt]

/-- The incoming field is retained at every past time; the actual heat
value is supplied at the terminal time. -/
noncomputable def completedVelocity (C h : ℝ) (u : VelocityField) : VelocityField :=
  fun z => if z.1 < 1 then u z else heatVelocity C h z

noncomputable def completedPressure (C h : ℝ) (p : PressureField) : PressureField :=
  fun z => if z.1 < 1 then p z else heatPressureField C h z

theorem completedVelocity_before C h u {z}
    (ht : z.1 < 1) : completedVelocity C h u z = u z := ite_eq_left ht

theorem completedPressure_before C h p {z}
    (ht : z.1 < 1) : completedPressure C h p z = p z := ite_eq_left ht

theorem realized_terminal_extension {F} (W : NominalProfile.Witness F)
    {D} (Q : ProfileHistories.Profiles D)
    {S} {lo hi} (M : FiniteModification W Q S lo hi)
    {s : Scheme S F.data.h W.axis.normalization} {d}
    (hd : RealizesScheme s M.contains d)
    (hbase : s.base = (modifiedScheme W Q M).base) (houter : s.B = nominalOuterRadius W)
    (hds : SmoothCoefficients d) (henergy : RestoredSquaredSwirl W Q (S := S))
    {a} (ha : StrictMono a) {x}
    (hx : x 2 = 0) (hs : 0 < AxisymmetricFields.radialEnergy x) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧
      EqOn (completedVelocity (nominalHeatNormalization W) F.data.h
        (baseVelocity a F.data.h W.axis.normalization d))
        (heatVelocity (nominalHeatNormalization W) F.data.h) U ∧
      EqOn (completedPressure (nominalHeatNormalization W) F.data.h
        (basePressure a F.data.h W.axis.normalization d))
        (heatPressureField (nominalHeatNormalization W) F.data.h) U ∧
      ContDiffOn ℝ ∞ (completedVelocity (nominalHeatNormalization W) F.data.h
        (baseVelocity a F.data.h W.axis.normalization d)) (U ∩ (Iic 1 ×ˢ (univ : Set Space))) ∧
      ContDiffOn ℝ ∞ (completedPressure (nominalHeatNormalization W) F.data.h
        (basePressure a F.data.h W.axis.normalization d)) (U ∩ (Iic 1 ×ˢ (univ : Set Space))) := by
  have he := realized_base_eq_heat W Q M hd hbase houter hds henergy ha
  exact (fun {h R C : ℝ}
      (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R)
      {u : VelocityField} {p : PressureField}
      (hu : EqOn u (heatVelocity C h) (cartesianExterior h R))
      (hp : EqOn p (heatPressureField C h) (cartesianExterior h R))
      {x : Space} (hx : x 2 = 0) (hs : 0 < AxisymmetricFields.radialEnergy x) ↦ show ∃ U, IsOpen U ∧ (1, x) ∈ U ∧
        EqOn (completedVelocity C h u) (heatVelocity C h) U ∧
        EqOn (completedPressure C h p) (heatPressureField C h) U ∧
        ContDiffOn ℝ ∞ (completedVelocity C h u) (U ∩ (Iic 1 ×ˢ (univ : Set Space))) ∧
        ContDiffOn ℝ ∞ (completedPressure C h p) (U ∩ (Iic 1 ×ˢ (univ : Set Space))) by
      obtain ⟨U, hU, hUx, hC, hA⟩ : ∃ U, IsOpen U ∧ (1, x) ∈ U ∧
      (∀ z ∈ U, 0 < AxisymmetricFields.radialEnergy z.2) ∧
      (∀ z ∈ U, z.1 < 1 → z ∈ cartesianExterior h R) := by
        let b : ℝ := AxisymmetricFields.radialEnergy x / (2 * (R + 1))
        have hb : 0 < b := div_pos hs (by positivity)
        let U : Set SpaceTime := {z | AxisymmetricFields.radialEnergy x / 2 <
            AxisymmetricFields.radialEnergy z.2 ∧
          1 - z.1 < SimilarityCoordinates.forwardScalar (2 * h) (z.2 2) b}
        refine ⟨U, ((isOpen_lt continuous_const
            ((AxisymmetricFields.contDiff_radialEnergy (n := ∞)).continuous.comp continuous_snd)).inter
            (isOpen_lt (continuous_const.sub continuous_fst) (show Continuous (fun z : SpaceTime =>
            SimilarityCoordinates.forwardScalar (2 * h) (z.2 2) b) by
                exact continuous_const.sub
                  ((((AxisymmetricFields.projection 2).continuous.comp continuous_snd).pow 2).mul continuous_const))) : IsOpen U), (show (1, x) ∈ U by
            constructor
            · linarith
            · simpa [SimilarityCoordinates.forwardScalar, hx] using hb), ?_, ?_⟩
        · intro z hz
          exact (half_pos hs).trans hz.1
        · intro z hz ht
          have hD : b * (2 * (R + 1)) = AxisymmetricFields.radialEnergy x :=
            div_mul_cancel₀ _ (by positivity)
          refine ⟨ht, ?_⟩
          change R < AxisymmetricFields.radialEnergy z.2 / q h (AxisymmetricFields.profilePoint z.1 z.2)
          apply (lt_div_iff₀ (q_pos hh hh1 ht : 0 < q h (AxisymmetricFields.profilePoint z.1 z.2))).2
          calc
            R * q h (AxisymmetricFields.profilePoint z.1 z.2) ≤ R * b :=
              mul_le_mul_of_nonneg_left (coordinateQ_lt_of_forward_lt (by linarith) (by linarith) hb (sub_pos.2 ht) hz.2 : q h (AxisymmetricFields.profilePoint z.1 z.2) < b).le hR
            _ < AxisymmetricFields.radialEnergy x / 2 := by linarith
            _ < AxisymmetricFields.radialEnergy z.2 := hz.1
      have heU : EqOn (completedVelocity C h u) (heatVelocity C h) U := by
        intro z hz
        by_cases ht : z.1 < 1
        · rw [completedVelocity_before C h u ht]
          exact hu (hA z hz ht)
        · exact ite_eq_right ht
      have heP : EqOn (completedPressure C h p) (heatPressureField C h) U := by
        intro z hz
        by_cases ht : z.1 < 1
        · rw [completedPressure_before C h p ht]
          exact hp (hA z hz ht)
        · exact ite_eq_right ht
      have hB : U ∩ (Iic 1 ×ˢ (univ : Set Space)) ⊆ closedCartesianHeatDomain :=
        fun z hz => ⟨hz.2.1, hC z hz.1⟩
      exact ⟨U, hU, hUx, heU, heP,
        ((heatVelocity_contDiffOn_closed C hh).mono hB).congr (fun _ hz => heU hz.1),
        ((heatPressureField_contDiffOn_closed C hh).mono hB).congr (fun _ hz => heP hz.1)⟩) F.data.h_pos F.data.h_lt_half
    (nominalExteriorRadius_pos W).le he.1 he.2 hx hs

end JointTerminalExtension

end

end NavierStokes.ModulatedExterior
