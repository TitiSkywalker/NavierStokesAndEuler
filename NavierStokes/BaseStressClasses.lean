module

public import NavierStokes.BaseContextAssembly
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
open ContinuousLinearMap

@[expose] public section

/-!
# Weighted classes of the actual base stress

The flat weight is transported exactly by the physical chart.  Only powers
of the reciprocal edge distance are enlarged.  All derivatives are actual
Fréchet derivatives, and every estimate is uniform over the dyadic bands.
-/

noncomputable section

namespace NavierStokes.BaseStressClasses

open Set Filter Function WeightedClasses
open scoped ContDiff Topology BigOperators

abbrev Point := BaseContextAssembly.Point
abbrev Chart := SlowBorelBase.Chart
abbrev Inner := SlowBorelBase.Inner

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

section Composition

variable {D E V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Weighted outer jets and a genuinely controlled inner map imply the
class of the composite.  In particular, no derivative estimate for the
composite itself is assumed. -/
theorem class_comp_of_outer_jets {s} {w} {α}
    {f : ℕ → E → V} {g : ℕ → D → E} {U}
    (hU : IsOpen U) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hg : UnweightedClass s 0 g) (hmap : ∀ n, MapsTo (g n) s.domain U)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hb : ∀ j, ∃ C, 0 ≤ C ∧ ∃ p, ∀ n x, x ∈ s.domain →
      ‖iteratedFDeriv ℝ j (f n) (g n x)‖ ≤ majorant s w α C p n x) :
    MemClass s w α (fun n x => f n (g n x)) := by
  refine ⟨hw, fun n => (hf n).comp (hg.smooth n) (hmap n), fun m => ?_⟩
  obtain ⟨C, hC, p, hp⟩ := (fun s w α
      (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) (a : ℕ → ℕ → D → ℝ)
      (ha : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ,
        ∀ n x, x ∈ s.domain → a j n x ≤ majorant s w α C p n x)
      m ↦ show ∃ C, 0 ≤ C ∧ ∃ p, ∀ n x, x ∈ s.domain →
        ∀ j ≤ m, a j n x ≤ majorant s w α C p n x by
      induction m with
      | zero =>
          obtain ⟨C, hC, p, hp⟩ := ha 0
          exact ⟨C, hC, p, fun n x hx j hj => by simpa [Nat.eq_zero_of_le_zero hj] using hp n x hx⟩
      | succ m ih =>
          obtain ⟨C, hC, p, hp⟩ := ih
          obtain ⟨B, hB, q, hq⟩ := ha (m+1)
          refine ⟨C+B, add_nonneg hC hB, p+q, fun n x hx j hj => ?_⟩
          have hF : majorant s w α C (p+q) n x + majorant s w α B (p+q) n x =
              majorant s w α (C+B) (p+q) n x := by unfold majorant; ring
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact (hp n x hx j (Nat.le_of_lt_succ hlt)).trans ((majorant_mono_degree s w α hC (Nat.le_add_right p q) n x (hw n x hx) : majorant s w α C p n x ≤ majorant s w α C (p+q) n x).trans
                  ((le_add_of_nonneg_right (majorant_nonneg s w α hB _ _ _ (hw n x hx))).trans_eq hF))
          · exact (hq n x hx).trans ((majorant_mono_degree s w α hB (Nat.le_add_left q p) n x (hw n x hx) : majorant s w α B q n x ≤ majorant s w α B (p+q) n x).trans
                  ((le_add_of_nonneg_left (majorant_nonneg s w α hC _ _ _ (hw n x hx))).trans_eq hF))) s w α hw
    (fun j n x => ‖iteratedFDeriv ℝ j (f n) (g n x)‖) hb m
  obtain ⟨B, hB, q, hq⟩ := hg.bounds m
  refine ⟨(m.factorial : ℝ) * C * (B+1)^m, by positivity, p+q*m, ?_⟩
  intro n x hx j hj
  have hD : 1 ≤ (B+1) * s.growth n x ^ q :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (s.one_le_growth n x : 1 ≤ s.growth n x))
  have hA : 0 ≤ majorant s w α C p n x := majorant_nonneg s w α hC _ _ _ (hw n x hx)
  have hE := norm_iteratedFDerivWithin_comp_le (hf n) (hg.smooth n) (nat_le_infty j)
    hU.uniqueDiffOn s.isOpen_domain.uniqueDiffOn (hmap n) hx
    (C := majorant s w α C p n x) (D := (B+1) * s.growth n x ^ q)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hU (hmap n hx)]
      exact hp n x hx i (hi.trans hj))
    (fun i hi hij => by
      rw [iteratedFDerivWithin_of_isOpen i s.isOpen_domain hx]
      have hi0 := hq n x hx i (hij.trans hj)
      simp [majorant, Real.rpow_zero, mul_one] at hi0
      exact hi0.trans ((mul_le_mul_of_nonneg_right (by linarith : B ≤ B+1)
        (pow_nonneg (s.growth_nonneg n x) q)).trans (by simpa using pow_le_pow_right₀ hD hi)))
  rw [iteratedFDerivWithin_of_isOpen j s.isOpen_domain hx] at hE
  calc
    _ ≤ (j.factorial : ℝ) * majorant s w α C p n x * ((B+1)*s.growth n x^q)^j := hE
    _ ≤ (m.factorial : ℝ) * majorant s w α C p n x * ((B+1)*s.growth n x^q)^m := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hA
      · apply pow_le_pow_right₀ hD hj
      · positivity
      · positivity
    _ = _ := by simp [majorant, mul_pow, pow_add]; ring

end Composition

section Rescaling

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Banach-valued recentering of actual blown jets.  The loss involves the
bounded normalized scale `rho`, never the inverse dyadic scale. -/
theorem scaled_jet_from_blown {f : Chart → V}
    (hf : ContDiffOn ℝ ∞ f BaseChartJets.sumRegion) {Q rho M} {w : Inner}
    (hQ : 0 < Q) (hrho : 0 < rho) (hw : 0 < w.1)
    (hM : 1 ≤ M) (hi : 1/rho ≤ M) j :
    ‖iteratedFDeriv ℝ j (f ∘ SlowBorelBase.scaleMap Q) (rho,w)‖ ≤
      ‖SlowBorelBase.blownJet j f (Q*rho,w)‖ * M^j := by
  have hb := PhaseJetBounds.norm_jet_comp_linear BaseChartJets.sumRegion_open (hf.comp (SlowBorelBase.scaleMap (Q*rho)).contDiff.contDiffOn
      (fun y hy => ⟨mul_pos (mul_pos hQ hrho) hy.1, hy.2⟩) : ContDiffOn ℝ ∞ (f ∘ SlowBorelBase.scaleMap (Q*rho)) BaseChartJets.sumRegion)
    (SlowBorelBase.scaleMap rho⁻¹) (show SlowBorelBase.scaleMap rho⁻¹ (rho,w) ∈ BaseChartJets.sumRegion by
        simpa [SlowBorelBase.scaleMap_apply, inv_mul_cancel₀ hrho.ne'] using
          (show ((1:ℝ),w) ∈ BaseChartJets.sumRegion from ⟨by norm_num, hw, mem_univ _⟩)) j
  rw [← (show f ∘ SlowBorelBase.scaleMap Q =
      (f ∘ SlowBorelBase.scaleMap (Q*rho)) ∘ SlowBorelBase.scaleMap rho⁻¹ by
      funext y
      change f (Q*y.1,y.2) = f (Q*rho*(rho⁻¹*y.1),y.2)
      congr 1
      apply Prod.ext
      · change Q*y.1 = Q*rho*(rho⁻¹*y.1)
        field_simp
      · rfl)] at hb
  apply hb.trans
  rw [(show SlowBorelBase.scaleMap rho⁻¹ (rho,w) = (1,w) by simp [SlowBorelBase.scaleMap_apply, inv_mul_cancel₀ hrho.ne'])]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (BaseChartJets.scaleMap_norm_le hM
      (by simpa [abs_of_pos (inv_pos.2 hrho), one_div] using hi) : ‖SlowBorelBase.scaleMap rho⁻¹‖ ≤ M) j) (norm_nonneg _)

end Rescaling

section NativeGeometry

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The exact normalized coordinates in the mean-variable order. -/
noncomputable def coordinates (x : Point) : Chart :=
  BaseChartJets.normalizedCoordinates F.data.h (BaseContextAssembly.slowCoordinates x)

theorem coordinates_unweighted U :
    UnweightedClass (BaseContextAssembly.nativeStrip W U) 0 (fun _ => coordinates (F := F)) := by
  apply BaseContextAssembly.unweighted_polynomial_pullback
    (BaseContextAssembly.nativeStrip W U)
    (BaseChartJets.normalizedCoordinates_polynomial F.data.h_pos F.data.h_lt_half
      (div_pos U.qlo_pos (by norm_num)) (BaseContextAssembly.native_geometry W U ℕ))
  exact fun _ => BaseContextAssembly.slowCoordinates_maps W U

/-- The source edge distance is the capped minimum of twice the two radial
log distances.  Thus it is at least the native strip distance. -/
theorem native_edgeDistance_le U
    {x : Point} (hx : x ∈ (BaseContextAssembly.nativeStrip W U).domain) :
    (BaseContextAssembly.nativeStrip W U).delta x ≤
      FinalSlowBase.edgeDistance W (coordinates (F := F) x).2 := by
  let r := PrimaryTargetBounds.profileRadius F.data.h (BaseContextAssembly.slowCoordinates x)
  let a := PrimaryTargetBounds.leftRadius W
  let b := PrimaryTargetBounds.rightRadius W
  have ha : 0 < a := PrimaryTargetBounds.leftRadius_pos W
  have hb : 0 < b := PrimaryTargetBounds.rightRadius_pos W
  have hr : r ∈ Ioo a b := (BaseContextAssembly.nativeStrip_mem W U x).1 hx |>.2
  have hrp : 0 < r := ha.trans hr.1
  have hX : r^2/2 = (coordinates (F := F) x).2.1 :=
    PrimaryTargetBounds.profileRadius_sq (F := F) (BaseContextAssembly.nativeStrip_time W U hx)
  have hA := PrimaryTargetBounds.log_square_half ha
  have hB := PrimaryTargetBounds.log_square_half hb
  rw [(show a^2/2 = NominalConeAssembly.activeLeft W by
      dsimp [a, PrimaryTargetBounds.leftRadius]
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos W).le)]
      ring)] at hA
  rw [(show b^2/2 = NominalConeAssembly.activeRight W by
      dsimp [b, PrimaryTargetBounds.rightRadius]
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos W).le)]
      ring)] at hB
  have hC := WeightedRadialPrimitive.logPosition_mem ha hr
  rw [(show (BaseContextAssembly.nativeStrip W U).delta x =
      WeightedRadialPrimitive.delta (WeightedRadialPrimitive.logLength a b)
        (WeightedRadialPrimitive.logPosition a r) by
      change WeightedRadialPrimitive.delta _ (WeightedRadialPrimitive.logPosition _
        (x.1 / Real.sqrt (MeanRankUpdate.chartQ (2*F.data.h) x))) = _
      rw [← PrimaryTargetBounds.meanPoint_scalar (F := F) x]
      rfl)]
  unfold FinalSlowBase.edgeDistance BaseResidual.activeDelta ActiveAnnulusWeight.edgeDistance
  rw [(show Real.log (coordinates (F := F) x).2.1 - FinalSlowBase.logLeft W =
      2 * WeightedRadialPrimitive.logPosition a r by
      rw [← hX, FinalSlowBase.logLeft, WeightedRadialPrimitive.logPosition,
        Real.log_div hrp.ne' ha.ne', PrimaryTargetBounds.log_square_half hrp, hA]
      ring), (show FinalSlowBase.logRight W - Real.log (coordinates (F := F) x).2.1 =
      2 * (WeightedRadialPrimitive.logLength a b - WeightedRadialPrimitive.logPosition a r) by
      rw [← hX, FinalSlowBase.logRight, WeightedRadialPrimitive.logLength,
        WeightedRadialPrimitive.logPosition, Real.log_div hb.ne' ha.ne',
        Real.log_div hrp.ne' ha.ne', PrimaryTargetBounds.log_square_half hrp, hB]
      ring)]
  exact min_le_min le_rfl (min_le_min (by linarith [hC.1]) (by linarith [hC.2]))

theorem inverse_edgeDistance_le_growth U
    n {x : Point} (hx : x ∈ (BaseContextAssembly.nativeStrip W U).domain) :
    (FinalSlowBase.edgeDistance W (coordinates (F := F) x).2)⁻¹ ≤
      (BaseContextAssembly.nativeStrip W U).growth n x := by
  let s := BaseContextAssembly.nativeStrip W U
  apply (inv_anti₀ (s.delta_pos x hx) (native_edgeDistance_le W U hx) : (FinalSlowBase.edgeDistance W (coordinates (F := F) x).2)⁻¹ ≤ (s.delta x)⁻¹).trans
  apply (le_max_right (1:ℝ) ((s.delta x)⁻¹)).trans
  exact le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) (s.one_le_slow n)

theorem coordinates_range U
    {x : Point} (hx : x ∈ (BaseContextAssembly.nativeStrip W U).domain) :
    (coordinates (F := F) x).1 ∈ Ioo (U.qlo/2) (BaseContextAssembly.geometryUpper U) :=
  (BaseContextAssembly.native_geometry W U ℕ).q_range 0 _
    (BaseContextAssembly.slowCoordinates_maps W U hx)

/-- Every fixed real power of the normalized positive scale has genuine
uniform jets on the moving strip, including as physical time tends to zero. -/
theorem coordinate_power_unweighted U (a : ℝ) :
    UnweightedClass (BaseContextAssembly.nativeStrip W U) 0
      (fun _ x => (coordinates (F := F) x).1 ^ a) := by
  have hA : 0 < U.qlo/2 := div_pos U.qlo_pos (by norm_num)
  exact BaseContextAssembly.unweighted_polynomial_pullback
    (BaseContextAssembly.nativeStrip W U) (((BaseChartJets.normalizedCoordinates_polynomial F.data.h_pos F.data.h_lt_half
        hA (BaseContextAssembly.native_geometry W U ℕ)).clm (fst ℝ ℝ Inner)).compact_comp isOpen_Ioi
        (show ContDiffOn ℝ ∞ (fun r => r^a) (Ioi 0) from
          fun r hr => (contDiffAt_id.rpow_const_of_ne hr.ne').contDiffWithinAt)
        (K := Icc (U.qlo/2) (BaseContextAssembly.geometryUpper U)) isCompact_Icc
        (fun r hr => hA.trans_le hr.1)
        (fun n p hp => ⟨((BaseContextAssembly.native_geometry W U ℕ).q_range n p hp).1.le,
          ((BaseContextAssembly.native_geometry W U ℕ).q_range n p hp).2.le⟩)) (fun _ => BaseContextAssembly.slowCoordinates_maps W U)

end NativeGeometry

section ActualStress

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The literal positive-order part of the normalized tensor. -/
noncomputable def correction (upper : ℝ) (B : ℕ) (y : Chart) : Inner :=
  FinalSlowBase.normalizedStress H v upper B y -
    BaseResidual.stressPair (FinalSlowBase.coefficients H v) 0 y.2

theorem correction_smooth upper B :
    ContDiffOn ℝ ∞ (correction H v upper B) BaseChartJets.sumRegion := by
  intro y hy
  exact ((FinalSlowBase.normalizedStress_smoothAt H v upper B hy.1).sub
    ((BaseResidual.stressPair_smooth (FinalSlowBase.coefficients_smooth H v) 0).contDiffAt.comp
      y contDiffAt_snd)).contDiffWithinAt

/-- The weighted normalized remainder estimate holds at every positive
physical scale.  Above one its actual blown jets vanish by the cutoff germ. -/
theorem correction_weighted_jets upper B m :
    ∃ D, 0 < D ∧ ∃ N, ∀ q, 0 < q → ∀ w ∈ FinalSlowBase.annulus W,
      ‖SlowBorelBase.blownJet m (correction H v upper B) (q,w)‖ ≤
        D * q ^ F.data.h * FinalSlowBase.weight W w * (FinalSlowBase.edgeDistance W w)⁻¹ ^ N := by
  obtain ⟨D, hD, N, hb⟩ := FinalSlowBase.weighted_jets H v upper B m
  refine ⟨D, hD, N, fun q hq w hw => ?_⟩
  by_cases hq1 : q ≤ 1
  · exact hb q hq hq1 w hw
  · have hz := AllBandBaseJets.correction_blownJet_eq_zero
      (FinalSlowBase.scales_admissible H v upper B).positive F.data.h
      (BaseResidual.stressPair (FinalSlowBase.coefficients H v)) (lt_of_not_ge hq1) w m
    change SlowBorelBase.blownJet m (correction H v upper B) (q,w) = 0 at hz
    rw [hz, norm_zero]
    have hw' : w ∈ BaseResidual.activeWindow (FinalSlowBase.logLeft W) (FinalSlowBase.logRight W) := by
      rwa [← FinalSlowBase.annulus_eq W]
    exact mul_nonneg (mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg hq.le _)) ((ActiveAnnulusWeight.radialWeight_pos hw'.1).le : 0 ≤ FinalSlowBase.weight W w))
      (pow_nonneg (inv_nonneg.2 (BaseResidual.activeDelta_bounds hw').1.le : 0 ≤ (FinalSlowBase.edgeDistance W w)⁻¹) N)

/-- The order-zero tensor, composed with the actual moving chart, keeps
the exact edge weight.  Its proof uses the checked profile-jet estimates. -/
theorem leading_composed_meanClass (hcone : LeadingStressWeights.FullTrueCone v)
    U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 0
      (fun _ x => BaseResidual.stressPair (FinalSlowBase.coefficients H v) 0
        (coordinates (F := F) x).2) := by
  let s := BaseContextAssembly.nativeStrip W U
  apply class_comp_of_outer_jets (s := s) (U := univ) isOpen_univ
    (fun _ => (BaseResidual.stressPair_smooth (FinalSlowBase.coefficients_smooth H v) 0).contDiffOn)
    ((coordinates_unweighted W U).map (snd ℝ ℝ Inner))
    (fun _ _ _ => mem_univ _) (fun _ x hx => s.zeta_nonneg x hx)
  intro j
  obtain ⟨D, hD, N, hb⟩ := FinalSlowBase.leading_coefficient_jets H v hcone j
  refine ⟨D, hD.le, N, fun n x hx => ?_⟩
  have hw : FinalSlowBase.weight W (coordinates (F := F) x).2 = s.zeta x :=
    (BaseContextAssembly.nativeStrip_weight W U hx).symm
  calc
    _ ≤ D * FinalSlowBase.weight W (coordinates (F := F) x).2 *
        (FinalSlowBase.edgeDistance W (coordinates (F := F) x).2)⁻¹ ^ N :=
      hb _ (BaseContextAssembly.nativeStrip_active W U hx)
    _ = D * s.zeta x * (FinalSlowBase.edgeDistance W (coordinates (F := F) x).2)⁻¹ ^ N := by rw [hw]
    _ ≤ D * s.zeta x * s.growth n x ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 ((s.delta_pos x hx).trans_le (native_edgeDistance_le W U hx) : 0 < FinalSlowBase.edgeDistance W (coordinates (F := F) x).2).le)
          (inverse_edgeDistance_le_growth W U n hx) N) (mul_nonneg hD.le (s.zeta_nonneg x hx))
    _ = _ := by simp [majorant, Real.rpow_zero]; ring

/-- The actual positive-order normalized tensor is one mean order smaller
after the band rescaling, uniformly over all bands. -/
theorem correction_composed_meanClass upper B
    U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (fun n x => correction H v upper B
        (SlowBorelBase.scaleMap (ChartScales.Q n) (coordinates (F := F) x))) := by
  let s := BaseContextAssembly.nativeStrip W U
  have hs n : ContDiffOn ℝ ∞
      (correction H v upper B ∘ SlowBorelBase.scaleMap (ChartScales.Q n)) BaseChartJets.sumRegion :=
    (correction_smooth H v upper B).comp (SlowBorelBase.scaleMap (ChartScales.Q n)).contDiff.contDiffOn
      (fun y hy => ⟨mul_pos (ChartScales.Q_pos n) hy.1, hy.2⟩)
  have hA (n : ℕ) : MapsTo (coordinates (F := F) ·) s.domain BaseChartJets.sumRegion := by
    intro x hx
    exact ⟨(div_pos U.qlo_pos (by norm_num)).trans (coordinates_range W U hx).1,
      (NominalConeAssembly.activeLeft_pos W).trans (BaseContextAssembly.nativeStrip_active W U hx).1.1, mem_univ _⟩
  apply class_comp_of_outer_jets (s := s) BaseChartJets.sumRegion_open hs
    (coordinates_unweighted W U) hA (fun _ x hx => s.zeta_nonneg x hx)
  intro j
  obtain ⟨D, hD, N, hb⟩ := correction_weighted_jets H v upper B j
  let K : ℝ := max 1 (1/(U.qlo/2))
  let R : ℝ := BaseContextAssembly.geometryUpper U
  have hR : 0 < R := BaseContextAssembly.geometryUpper_pos U
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨D * R^F.data.h * K^j, by positivity, N, fun n x hx => ?_⟩
  have hqp : 0 < (coordinates (F := F) x).1 := (hA n hx).1
  have hqr := coordinates_range W U hx
  have hC : FinalSlowBase.weight W (coordinates (F := F) x).2 = s.zeta x :=
    (BaseContextAssembly.nativeStrip_weight W U hx).symm
  have hB : 0 < FinalSlowBase.edgeDistance W (coordinates (F := F) x).2 :=
    (s.delta_pos x hx).trans_le (native_edgeDistance_le W U hx)
  calc
    _ ≤ ‖SlowBorelBase.blownJet j (correction H v upper B)
        (ChartScales.Q n * (coordinates (F := F) x).1, (coordinates (F := F) x).2)‖ * K^j := (scaled_jet_from_blown (correction_smooth H v upper B)
            (ChartScales.Q_pos n) hqp ((hA n hx).2.1 : 0 < (coordinates (F := F) x).2.1) hK ((one_div_le_one_div_of_le (div_pos U.qlo_pos (by norm_num)) hqr.1.le).trans (le_max_right _ _) : 1 / (coordinates (F := F) x).1 ≤ K) j)
    _ ≤ (D * (ChartScales.Q n * (coordinates (F := F) x).1)^F.data.h *
        FinalSlowBase.weight W (coordinates (F := F) x).2 *
        (FinalSlowBase.edgeDistance W (coordinates (F := F) x).2)⁻¹^N) * K^j :=
      mul_le_mul_of_nonneg_right (hb (ChartScales.Q n * (coordinates (F := F) x).1)
          (mul_pos (ChartScales.Q_pos n) hqp) _ (BaseContextAssembly.nativeStrip_active W U hx)) (pow_nonneg (zero_le_one.trans hK) j)
    _ = (D * (ChartScales.Q n * (coordinates (F := F) x).1)^F.data.h * s.zeta x *
        (FinalSlowBase.edgeDistance W (coordinates (F := F) x).2)⁻¹^N) * K^j := by rw [hC]
    _ ≤ (D * (s.epsilon n * R^F.data.h) * s.zeta x * s.growth n x^N) * K^j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hK) j)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (ChartScales.Q n * (coordinates (F := F) x).1)^F.data.h ≤
      s.epsilon n * R^F.data.h by
            rw [Real.mul_rpow (ChartScales.Q_pos n).le hqp.le]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqp.le hqr.2.le F.data.h_pos.le)
              (Real.rpow_nonneg (ChartScales.Q_pos n).le _)) hD.le) (s.zeta_nonneg x hx))
        (pow_le_pow_left₀ (inv_nonneg.2 hB.le)
            (inverse_edgeDistance_le_growth W U n hx) N) (pow_nonneg (inv_nonneg.2 hB.le) N)
        (mul_nonneg (mul_nonneg hD.le (mul_nonneg (s.epsilon_pos n).le
          (Real.rpow_nonneg hR.le _))) (s.zeta_nonneg x hx))
    _ = _ := by simp [majorant, Real.rpow_one]; ring

/-- The band scalar is exactly the first power of the class parameter. -/
theorem epsilon_bandBound U :
    BandBound (BaseContextAssembly.nativeStrip W U) 1 (ChartScales.epsilon F.data.h) := by
  refine ⟨1, zero_le_one, 0, fun n => ?_⟩
  change ‖ChartScales.epsilon F.data.h n‖ ≤
    1 * (ChartScales.epsilon F.data.h n)^(1:ℝ) * BaseContextAssembly.slowScale n^0
  simp [Real.norm_of_nonneg (ChartScales.epsilon_pos F.data.h n).le,
    Real.rpow_one, one_mul, pow_zero, mul_one, le_refl]

include H in
/-- Raw positive-radius formula for the literal leading stress, including
the exact physical power of the normalized similarity scale. -/
theorem raw_leading_meanClass (hcone : LeadingStressWeights.FullTrueCone v)
    U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (fun n x => (ChartScales.epsilon F.data.h n *
        (coordinates (F := F) x).1 ^ (-CoordinateAlgebra.A F.data.h-1/2)) •
          FinalSlowBase.leadingStress v (coordinates (F := F) x).2) := by
  apply CurlClassBounds.class_congr (show MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (fun n x => (ChartScales.epsilon F.data.h n *
        (coordinates (F := F) x).1 ^ (-CoordinateAlgebra.A F.data.h-1/2)) •
        BaseResidual.stressPair (FinalSlowBase.coefficients H v) 0 (coordinates (F := F) x).2) by
      simpa [zero_add, smul_smul] using (show MeanClass (BaseContextAssembly.nativeStrip W U) 0
        (fun _ x => (coordinates (F := F) x).1 ^ (-CoordinateAlgebra.A F.data.h-1/2) •
          BaseResidual.stressPair (FinalSlowBase.coefficients H v) 0 (coordinates (F := F) x).2) by
          simpa [UnweightedClass, one_mul, zero_add] using
            (coordinate_power_unweighted W U (-CoordinateAlgebra.A F.data.h-1/2)).smul
              (leading_composed_meanClass H v hcone U)).band_smul (epsilon_bandBound (W := W) U))
  intro n x hx
  dsimp
  have hw := BaseContextAssembly.nativeStrip_active W U hx
  rw [FinalSlowBase.leading_stress_eq H v (p := (coordinates (F := F) x).2)
    ((NominalConeAssembly.activeLeft_pos W).trans hw.1.1).le (abs_le.2 hw.2)]

/-- Raw positive-radius formula for the higher stress remainder.  The
extra mean order follows from the actual weighted Borel estimate and the
physical band factor, without a lower bound on the flat weight. -/
theorem raw_higher_meanClass upper B
    U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x => (ChartScales.epsilon F.data.h n *
        (coordinates (F := F) x).1 ^ (-CoordinateAlgebra.A F.data.h-1/2)) •
          (FinalSlowBase.normalizedStress H v upper B
              (SlowBorelBase.scaleMap (ChartScales.Q n) (coordinates (F := F) x)) -
            FinalSlowBase.leadingStress v (coordinates (F := F) x).2)) := by
  apply CurlClassBounds.class_congr (show MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x => (ChartScales.epsilon F.data.h n *
        (coordinates (F := F) x).1 ^ (-CoordinateAlgebra.A F.data.h-1/2)) •
        correction H v upper B (SlowBorelBase.scaleMap (ChartScales.Q n) (coordinates (F := F) x))) by
      simpa [show (1:ℝ)+1=2 by norm_num, smul_smul] using
        (show MeanClass (BaseContextAssembly.nativeStrip W U) 1
        (fun n x => (coordinates (F := F) x).1 ^ (-CoordinateAlgebra.A F.data.h-1/2) •
          correction H v upper B (SlowBorelBase.scaleMap (ChartScales.Q n) (coordinates (F := F) x))) by
            simpa [UnweightedClass, one_mul, zero_add] using
              (coordinate_power_unweighted W U (-CoordinateAlgebra.A F.data.h-1/2)).smul
                (correction_composed_meanClass H v upper B U)).band_smul (epsilon_bandBound (W := W) U))
  intro n x hx
  have hw := BaseContextAssembly.nativeStrip_active W U hx
  simp [correction, SlowBorelBase.scaleMap_apply]
  rw [FinalSlowBase.leading_stress_eq H v (p := (coordinates (F := F) x).2)
    ((NominalConeAssembly.activeLeft_pos W).trans hw.1.1).le (abs_le.2 hw.2)]

/-- The full raw stress has mean order one. -/
theorem raw_stress_meanClass (hcone : LeadingStressWeights.FullTrueCone v)
    upper B U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (fun n x => (ChartScales.epsilon F.data.h n *
        (coordinates (F := F) x).1 ^ (-CoordinateAlgebra.A F.data.h-1/2)) •
          FinalSlowBase.normalizedStress H v upper B
            (SlowBorelBase.scaleMap (ChartScales.Q n) (coordinates (F := F) x))) := by
  apply CurlClassBounds.class_congr (((raw_higher_meanClass H v upper B U).mono_exponent (by norm_num : (1:ℝ) ≤ 2)).add (raw_leading_meanClass H v hcone U))
  intro n x hx
  simp [smul_sub, sub_add_cancel]

/-- The leading term of the same actual base context belongs to `M₁`. -/
theorem leadingVirtualStress_meanClass (hcone : LeadingStressWeights.FullTrueCone v)
    U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (BaseContextAssembly.leadingVirtualStress H v) := by
  apply CurlClassBounds.class_congr (raw_leading_meanClass H v hcone U)
  intro n x hx
  exact (BaseContextAssembly.leadingVirtualStress_eq H v n
    (BaseContextAssembly.nativeStrip_time W U hx) (BaseContextAssembly.nativeStrip_radius W U hx)).symm

/-- Actual virtual stress, with the signed-radius extension fixed by the
base context.  On this native strip the radius is strictly positive. -/
theorem virtualStress_meanClass (hcone : LeadingStressWeights.FullTrueCone v)
    upper B U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (BaseContextAssembly.virtualStress H v upper B) := by
  apply CurlClassBounds.class_congr (raw_stress_meanClass H v hcone upper B U)
  intro n x hx
  exact (BaseContextAssembly.virtualStress_normalized H v upper B n
    (BaseContextAssembly.nativeStrip_time W U hx) (BaseContextAssembly.nativeStrip_radius W U hx)).symm

/-- The difference between the actual virtual tensor and its actual
leading term belongs to `M₂`, with constants uniform over every band. -/
theorem higherStress_meanClass upper B
    U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x => BaseContextAssembly.virtualStress H v upper B n x -
        BaseContextAssembly.leadingVirtualStress H v n x) := by
  apply CurlClassBounds.class_congr (raw_higher_meanClass H v upper B U)
  intro n x hx
  dsimp
  rw [BaseContextAssembly.virtualStress_normalized H v upper B n
      (BaseContextAssembly.nativeStrip_time W U hx) (BaseContextAssembly.nativeStrip_radius W U hx),
    BaseContextAssembly.leadingVirtualStress_eq H v n
      (BaseContextAssembly.nativeStrip_time W U hx) (BaseContextAssembly.nativeStrip_radius W U hx)]
  exact smul_sub _ _ _

/-- The two physical tensor entries can be consumed separately by the
correction step, retaining the same strip and class exponent. -/
theorem virtualStress_components (hcone : LeadingStressWeights.FullTrueCone v)
    upper B U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (fun n x => (BaseContextAssembly.virtualStress H v upper B n x).1) ∧
    MeanClass (BaseContextAssembly.nativeStrip W U) 1
      (fun n x => (BaseContextAssembly.virtualStress H v upper B n x).2) := by
  have hs := virtualStress_meanClass H v hcone upper B U
  exact ⟨hs.map (fst ℝ ℝ ℝ), hs.map (snd ℝ ℝ ℝ)⟩

theorem higherStress_components upper B
    U :
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x => (BaseContextAssembly.virtualStress H v upper B n x).1 -
        (BaseContextAssembly.leadingVirtualStress H v n x).1) ∧
    MeanClass (BaseContextAssembly.nativeStrip W U) 2
      (fun n x => (BaseContextAssembly.virtualStress H v upper B n x).2 -
        (BaseContextAssembly.leadingVirtualStress H v n x).2) := by
  have hs := higherStress_meanClass H v upper B U
  exact ⟨hs.map (fst ℝ ℝ ℝ), hs.map (snd ℝ ℝ ℝ)⟩

end ActualStress

end NavierStokes.BaseStressClasses
