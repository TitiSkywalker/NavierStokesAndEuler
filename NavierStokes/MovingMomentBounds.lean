module

public import NavierStokes.LocalRankDefect
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics
public import NavierStokes.VariableGaugeMean

@[expose] public section

/-!
# Actual moments on the moving profile strip

The moment map integrates the given fields. It preserves the epsilon
exponent using the same moving edge weight. The containing annulus is used
only to justify the actual integrals and local smoothness.
-/

noncomputable section

namespace NavierStokes.MovingMomentBounds

open Set Filter MeasureTheory CorrectionState WeightedClasses MeanIncrementBounds
open VariableGaugeMean LocalSignedRequest
open scoped ContDiff Topology BigOperators

section Moments

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab

/-- A smooth radial multiplier is bounded on the actual moving strip by
the compact containing annulus supplied by the positive coordinate range. -/
theorem radialCoefficient_unweighted {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) 0
      (fun _ x => q x.1) := by
  obtain ⟨a₀, b₀, R, _, _, _, hB, hF, hE, _⟩ := qLength_reference_bounds U ha hab
  apply unweighted_of_finiteJetBounds _ _ (hq.comp contDiff_fst).contDiffOn
  intro m
  obtain ⟨C, _, hb⟩ := WeightedRadialPrimitive.cutoff_finiteJet_bound
    (E := PressureStream.Plane × PressureStream.Plane) a₀ b₀ q hq m
  refine ⟨C, ?_⟩
  intro j hj x hx
  obtain ⟨hA, hD⟩ := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).1 hx
  have hC := hB x.2.1 hA
  apply hb j hj x
  constructor
  · apply (hF _ hA).trans
    simpa [mul_comm] using ((lt_div_iff₀ hC).1 hD.1).le
  · apply le_trans ((div_lt_iff₀ hC).1 hD.2).le
    simpa [mul_comm] using hE _ hA

/-- Actual pressure-mass integration sends the moving mean class to the
slow class. The proof bounds the actual jets before integrating them. -/
theorem pressureMass_mem {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    UnweightedClass
      (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL) α
      (fun n => PressureStream.pressureMass (f n)) := by
  obtain ⟨a₀, b₀, R, _, hF, _, _, hE, hD, _⟩ := qLength_reference_bounds U ha hab
  have hA (n : ℕ) : PhysicalMeanDomain.SupportedOn a₀ b₀ U.carrier (f n) :=
    fun x hx hn => ⟨(hE _ hx).trans (hs n x hx hn).1,
      (hs n x hx hn).2.trans (hD _ hx)⟩
  have hm := fun n => PhysicalMeanDomain.liftedPressureMass_contDiffOn U.isOpen (hf n) (hA n)
  refine ⟨fun _ _ _ => zero_le_one, ?_, ?_⟩
  · intro n
    exact (hm n).comp (MeanMomentBounds.insertSlow (P := PressureStream.Plane)).contDiff.contDiffOn
      (fun _ hp => hp)
  · intro m
    obtain ⟨C, hC, k, hB⟩ := ((meanClass_moving_localBandJets U ha hcL hcR ε L hε hεone hL hf hs hclass).liftedPressureMass hF.le U.isOpen hf hA) m
    refine ⟨C, hC, k, ?_⟩
    intro n s hsu j hj
    change ‖iteratedFDeriv ℝ j
      (MeanMomentBounds.liftedPressureMass (f n) ∘ MeanMomentBounds.insertSlow) s‖ ≤ _
    rw [MeanRankUpdate.iteratedFDeriv_comp_linear (PhysicalMeanDomain.slowDomain_open U.isOpen)
      (hm n) MeanMomentBounds.insertSlow j hsu]
    have hn := (iteratedFDeriv ℝ j (MeanMomentBounds.liftedPressureMass (f n))
      (MeanMomentBounds.insertSlow s)).norm_compContinuousLinearMap_le
        (fun _ => MeanMomentBounds.insertSlow (P := PressureStream.Plane))
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    simpa [majorant, StripData.growth, PhysicalMeanDomain.localSlowStripData,
      MeanMomentBounds.slowStripData, inv_one, max_self, mul_one] using (hn.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) MeanMomentBounds.norm_insertSlow_le : ‖MeanMomentBounds.insertSlow (P := PressureStream.Plane)‖ ^ j ≤ 1)).trans
          (hB n (MeanMomentBounds.insertSlow s) hsu j hj)))

theorem radialMoment_mem {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    k :
    UnweightedClass
      (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL) α
      (radialMoment k f) := by
  exact pressureMass_mem U ha hab hcL hcR ε L hε hεone hL
    (fun n => (contDiffOn_fst.pow k).mul (hf n))
    (fun n x hx hn => hs n x hx (right_ne_zero_of_mul hn)) (show MeanClass
      (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n x => x.1 ^ k * f n x) by
        have he := (radialCoefficient_unweighted U ha hab hcL hcR ε L hε hεone hL (contDiff_id.pow k)).mul hclass
        simp [one_mul, zero_add, id_eq] at he
        exact he)


end Moments

open Set Filter MeasureTheory CorrectionState WeightedClasses MeanIncrementBounds
open VariableGaugeMean LocalSignedRequest
open scoped ContDiff Topology BigOperators

section Support

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

def Support (a b : ℝ) (ell : S → ℝ) (U : Set S) (f : ScalarField (PressureStream.Lift S)) : Prop :=
  ∀ n, SupportedGauge a b ell U (f n)

namespace Support
open scoped ContDiff Topology BigOperators

variable {a b : ℝ} {ell : S → ℝ} {U : Set S} {f g : ScalarField (PressureStream.Lift S)}

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem add (hf : Support a b ell U f) (hg : Support a b ell U g) : Support a b ell U (f + g) := by
  intro n x hx hn
  by_cases hz : f n x = 0
  · exact hg n x hx (by simpa [Pi.add_apply, hz, zero_add] using hn)
  · exact hf n x hx hz

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem neg (hf : Support a b ell U f) : Support a b ell U (-f) :=
  fun n x hx hn => hf n x hx (neg_ne_zero.1 hn)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sub (hf : Support a b ell U f) (hg : Support a b ell U g) : Support a b ell U (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem mul_left (hf : Support a b ell U f) g :
    Support a b ell U (g * f) := fun n x hx hn => hf n x hx (right_ne_zero_of_mul hn)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem mul_right (hf : Support a b ell U f) g :
    Support a b ell U (f * g) := fun n x hx hn => hf n x hx (left_ne_zero_of_mul hn)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem smul (hf : Support a b ell U f) (r : ℝ) : Support a b ell U (r • f) :=
  fun n x hx hn => hf n x hx (right_ne_zero_of_mul hn)

theorem directional (hf : Support a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    v : Support a b ell U (fun n x => fderiv ℝ (f n) x v) :=
  fun n => fderiv_apply_supportedGauge hU hl (hf n) (fun _ => v)

theorem dr (hf : Support a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) : Support a b ell U (o.dr f) := by
  convert! ((hf.directional hU hl o.eR).add
      ((hf.directional hU hl o.vR).mul_left (fun n x => o.radialFrequency n * o.radialProfile x))) using 1
  funext n x
  simp [Operators.dr, graphDerivative, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  ring

theorem dz (hf : Support a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) : Support a b ell U (o.dz f) :=
  (hf.directional hU hl o.eZ).mul_left (fun n _ => o.epsilon n)

theorem time (hf : Support a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) : Support a b ell U (o.time f) :=
  ((hf.directional hU hl o.eT).mul_left (fun n _ => o.epsilon n)).neg.add
    ((hf.directional hU hl o.vT).mul_left (fun n _ => o.fastCoefficient n))

theorem radialDiv (hf : Support a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) r : Support a b ell U (o.radialDiv r f) :=
  (hf.dr hU hl o).add ((hf.mul_left o.invRadius).smul r)

theorem viscosity (hf : Support a b ell U f) (hU : IsOpen U) (hl : ContinuousOn ell U)
    (o : Operators (PressureStream.Lift S)) r : Support a b ell U (o.viscosity r f) :=
  (((((hf.dr hU hl o).dr hU hl o).add ((hf.dr hU hl o).mul_left o.invRadius)).add
    ((hf.dz hU hl o).dz hU hl o)).sub
      (((hf.mul_left o.invRadius).mul_left o.invRadius).smul r)).mul_left (fun n _ => o.epsilon n)

end Support

structure SupportedTriple (a b : ℝ) (ell : S → ℝ) (U : Set S)
    (m : Triple (PressureStream.Lift S)) : Prop where
  radial : Support a b ell U m.radial
  angular : Support a b ell U m.angular
  axial : Support a b ell U m.axial

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem SupportedTriple.updated {a b} {ell} {U}
    {m h : Triple (PressureStream.Lift S)} (hm : SupportedTriple a b ell U m)
    (hh : SupportedTriple a b ell U h) : SupportedTriple a b ell U (updated m h) :=
  ⟨hm.radial.add hh.radial, hm.angular.add hh.angular, hm.axial.add hh.axial⟩

theorem gr_support {a b} {ell} {U}
    (hU : IsOpen U) (hl : ContinuousOn ell U)
    o base m
    (W : Fin 3 → Fin 3 → ScalarField (PressureStream.Lift S)) (hm : SupportedTriple a b ell U m)
    (hW : ∀ i j, Support a b ell U (W i j)) : Support a b ell U (gr o base m W) := (((((hm.radial.time hU hl o).add (((((hm.radial.mul_left base.radial).smul 2).add (hm.radial.mul_right m.radial) : Support a b ell U (radialRadial base m)).add (hW 0 0)).radialDiv hU hl o 1)).add
    (((((hm.axial.mul_left base.radial).add (hm.radial.mul_right base.axial)).add
        (hm.radial.mul_right m.axial) : Support a b ell U (axialRadial base m)).add (hW 2 0)).dz hU hl o)).sub (((((hm.angular.mul_left base.angular).smul 2).add (hm.angular.mul_right m.angular) : Support a b ell U (radialAngular base m)).add (hW 1 1)).mul_left o.invRadius)).sub
      (hm.radial.viscosity hU hl o 1)).neg

end Support

section Remainders

open DefectIncrementBounds

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab in
/-- Actual equation-(32) remainders gain their full exponent under the
moving moment map. Every covariance and differentiated mean term remains
in the source before integration. -/
theorem remainders_mem {o : Operators Point} {base m h : Triple Point} {κ H}
    (hop : LocalRankDefect.LocalOperators U.carrier o)
    (hbs : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base)
    (hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) m)
    (hhc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) h)
    (hms : SupportedTriple a b (qLength coord) U.carrier m)
    (hhs : SupportedTriple a b (qLength coord) U.carrier h)
    (W : Fin 3 → Fin 3 → CorrectionState.ScalarField Point) (hWc : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (W i j))
    (hWs : ∀ i j, Support a b (qLength coord) U.carrier (W i j))
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) o κ)
    (hb : BaseBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) base)
    (hm : MeanIncrementBounds.CumulativeBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) m)
    (hh : IncrementBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H h)
    (hH : 9 / 10 ≤ H) i :
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      (H + 9 / 10 - 2 * κ) (fun n x => remainders o base m h W n x i) := by
  obtain ⟨a₀, b₀, R₀, ha₀, _, _, _, hC, hB, _⟩ := qLength_reference_bounds U ha hab
  have hA {f : CorrectionState.ScalarField Point} (hs : Support a b (qLength coord) U.carrier f) :
      ∀ n, PhysicalMeanDomain.SupportedOn a₀ b₀ U.carrier (f n) := by
    intro n x hx hn
    exact ⟨(hC _ hx).trans (hs n x hx hn).1, (hs n x hx hn).2.trans (hB _ hx)⟩
  have hml : LocalRankDefect.LocalTriple a₀ b₀ U.carrier m :=
    ⟨⟨hmc.radial, hA hms.radial⟩, ⟨hmc.angular, hA hms.angular⟩, ⟨hmc.axial, hA hms.axial⟩⟩
  have hhl : LocalRankDefect.LocalTriple a₀ b₀ U.carrier h :=
    ⟨⟨hhc.radial, hA hhs.radial⟩, ⟨hhc.angular, hA hhs.angular⟩, ⟨hhc.axial, hA hhs.axial⟩⟩
  have hrc := actualRadialError_mem ho hb hm hh hH W
    (fun i j n => (hWc i j n).mono (fun x hx =>
      ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).1 hx).1))
  have hrl := LocalRankDefect.actualRadialError_localShell ha₀ U.isOpen hbs hml hhl hop W (fun (i j : Fin 3) ↦ (⟨hWc i j, hA (hWs i j)⟩ : LocalRankDefect.LocalShell a₀ b₀ U.carrier (W i j)))
  have hl : ContinuousOn (qLength coord) U.carrier :=
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun x hx => U.time_pos x hx)).continuousOn
  have hrs : Support a b (qLength coord) U.carrier (actualRadialError o base m h W) :=
    ((gr_support U.isOpen hl o base (updated m h) W (hms.updated hhs) hWs).sub
      (gr_support U.isOpen hl o base m W hms hWs)).sub
      (((hhs.angular.mul_left base.angular).smul 2).mul_left o.invRadius)
  fin_cases i
  · exact (radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hrl.smooth hrs hrc 0)
  · exact (radialMoment_mem U ha hab hcL hcR ε L hε hεone hL
      (LocalRankDefect.thetaQuadratic_localShell hml hhl).smooth (((hms.axial.mul_right h.angular).add (hhs.axial.mul_right m.angular)).add
          (hhs.axial.mul_right h.angular) : Support a b (qLength coord) U.carrier (thetaQuadratic m h)) (thetaQuadratic_mem ho hm hh hH) 2)
  · exact Class.sub (radialMoment_mem U ha hab hcL hcR ε L hε hεone hL
      (LocalRankDefect.axialQuadratic_localShell hml hhl).smooth (((hms.axial.mul_right h.axial).smul 2).add (hhs.axial.mul_right h.axial) : Support a b (qLength coord) U.carrier (axialQuadratic m h)) (axialQuadratic_mem ho hm hh hH) 1) (Class.smul (radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hrl.smooth hrs hrc 2) (1 / 2))

end Remainders

section RankDefect

variable {coord cL cR : ℝ} (U : SlowRegion coord)
    (g : GaugeData PressureStream.Plane) (r : RankData PressureStream.Plane)
    (ha : 0 < g.radial.inner) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)
    (axial : PressureStream.Plane × PressureStream.Plane)
    (c : Context Point) (u : State Point)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)

include hell hg in
/-- The actual five-row rank stage gains the defect exponent on the
original moving strip. The row cancellation is derived from RankGeometry;
the pressure source and quadratic remainders are integrated literally. -/
theorem rankStage_defect_class {κ H}
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbc : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) u.mean)
    (hms : SupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier u.mean)
    (hWc : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (u.covariance i j))
    (hWs : ∀ i j, Support g.radial.inner g.radial.outer (qLength coord) U.carrier (u.covariance i j))
    (hV : LocalRankDefect.IsSlowOn U.carrier c.base.angular)
    (hG : LocalRankDefect.IsSlowOn U.carrier c.base.axial)
    (ho : OperatorBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      c.operators κ)
    (hb : BaseBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL) c.base)
    (hm : MeanIncrementBounds.CumulativeBounds
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL) u.mean)
    (hi : IncrementBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      H (rankIncrementState g r axial c u)) (hH : 9 / 10 ≤ H) i :
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      (H + 9 / 10 - 2 * κ) (fun n x => debt c (rankStageState g r axial c u) n x i) := by
  obtain ⟨a₀, b₀, R₀, ha₀, hC, _, _, hE, hD, _⟩ :=
    qLength_reference_bounds U ha g.radial.inner_lt_outer
  have hl (n : ℕ) (x : PressureStream.Plane) (hx : x ∈ U.carrier) : a₀ ≤ r.length n x * r.inner := by
    have hh := hg.gauge_left n x hx
    rw [hell n] at hh
    exact (hE x hx).trans hh
  have hr (n : ℕ) (x : PressureStream.Plane) (hx : x ∈ U.carrier) : r.length n x * r.outer ≤ b₀ := by
    have hh := hg.gauge_right n x hx
    rw [hell n] at hh
    exact hh.trans (hD x hx)
  have hB {f : ScalarField Point}
      (hs : Support g.radial.inner g.radial.outer (qLength coord) U.carrier f) :
      ∀ n, PhysicalMeanDomain.SupportedOn a₀ b₀ U.carrier (f n) := by
    intro n x hx hn
    exact ⟨(hE _ hx).trans (hs n x hx hn).1, (hs n x hx hn).2.trans (hD _ hx)⟩
  apply LinearWaveBounds.class_congr (remainders_mem U ha g.radial.inner_lt_outer hcL hcR ε L hε hεone hL hop hbc hmc
      (hg.increment_localTriple ha₀ hC U.isOpen hl hr axial).smooth hms (show SupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier
        (rankIncrementState g r axial c u) by
          have hA (n : ℕ) {f : Point → ℝ}
              (hs : SupportedGauge r.inner r.outer (r.length n) U.carrier f) :
              SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier f := by
            intro z hz hn
            obtain ⟨hzl, hzr⟩ := hs z hz hn
            have hgl := hg.gauge_left n z.2.1 hz
            have hgr := hg.gauge_right n z.2.1 hz
            rw [hell n] at hgl hgr
            exact ⟨hgl.trans hzl, hzr.trans hgr⟩
          exact ⟨fun n => hA n (hg.increment_supportedGauge ha₀ hC U.isOpen hl hr axial n).1,
            fun n => hA n (hg.increment_supportedGauge ha₀ hC U.isOpen hl hr axial n).2.1,
            fun n => hA n (hg.increment_supportedGauge ha₀ hC U.isOpen hl hr axial n).2.2⟩) u.covariance hWc hWs ho hb hm hi hH i)
  intro n x hx
  exact congrArg (fun v => v i)
    (hg.debt_eq_remainders ha₀ hC U.isOpen hl hr axial hop hbc (⟨⟨hmc.radial, hB hms.radial⟩, ⟨hmc.angular, hB hms.angular⟩,
        ⟨hmc.axial, hB hms.axial⟩⟩ : LocalRankDefect.LocalTriple a₀ b₀ U.carrier u.mean) (fun (i j : Fin 3) ↦ (⟨hWc i j, hB (hWs i j)⟩ : LocalRankDefect.LocalShell a₀ b₀ U.carrier (u.covariance i j))) hV hG n hx).symm

include hell hg in
theorem rankStage_defectBounds {κ H σ}
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbc : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hmc : SmoothTriple (PhysicalMeanDomain.slowDomain U.carrier) u.mean)
    (hms : SupportedTriple g.radial.inner g.radial.outer (qLength coord) U.carrier u.mean)
    (hWc : ∀ i j, SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) (u.covariance i j))
    (hWs : ∀ i j, Support g.radial.inner g.radial.outer (qLength coord) U.carrier (u.covariance i j))
    (hV : LocalRankDefect.IsSlowOn U.carrier c.base.angular)
    (hG : LocalRankDefect.IsSlowOn U.carrier c.base.axial)
    (ho : OperatorBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      c.operators κ)
    (hb : BaseBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL) c.base)
    (hm : MeanIncrementBounds.CumulativeBounds
      (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL) u.mean)
    (hi : IncrementBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      H (rankIncrementState g r axial c u)) (hH : 9 / 10 ≤ H)
    (hσ : 1 + σ ≤ H + 9 / 10 - 2 * κ) :
    DefectBounds (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      σ c (rankStageState g r axial c u) := by
  intro i
  exact (rankStage_defect_class U g r ha hcL hcR ε L hε hεone hL hell axial c u hg
    hop hbc hmc hms hWc hWs hV hG ho hb hm hi hH i).mono_exponent hσ

end RankDefect

end NavierStokes.MovingMomentBounds
