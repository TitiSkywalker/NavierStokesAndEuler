module

public import NavierStokes.ActualSignedExterior
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# The actual signed carrier profiles on their Prepared regions

The family keeps each label's genuine Prepared phase domain.  The closed
one-mesh mask support lies strictly inside the open two-mesh domain at
positive time.  This proves the physical closure-coverage condition without
extending the profile functions across a native domain boundary.
-/

noncomputable section

namespace NavierStokes.ActualSignedNativeProfiles

open Set Function Filter WeightedClasses PhaseJetBounds
open CorrectionInitialization PhysicalWaveSum
open scoped ContDiff Topology


abbrev Label := ActualSignedPhysicalBinding.Label
abbrev NativeLabel (B N0 : ℕ) :=
  ActualSignedPhysicalData.NativeLabel (ActualSignedExterior.labels B N0)
abbrev Slow := PhaseCalculus.Slow
abbrev Frequency := TorusInverse.Frequency
abbrev LiftPoint := PhysicalGraphBounds.LiftPoint

variable {B N0 : ℕ}

/-- No Prepared data is chosen for omitted physical labels. -/
noncomputable def region (B N0 : ℕ) (L : BandLabel) : Set Slow := by
  classical
  exact if hL : L ∈ ActualSignedExterior.labels B N0 then
    (ActualSignedPhysicalBinding.domain
      (ActualSignedExterior.actualLabel ⟨L.val,L.property,hL⟩)).carrier 0
  else ∅

theorem region_open B N0 L : IsOpen (region B N0 L) := by
  unfold region
  split_ifs
  · exact (ActualSignedPhysicalBinding.domain _).isOpen _
  · exact isOpen_empty

noncomputable def profilePair (B : ℕ) (n : ℕ) (p : Slow) : ℝ × ℝ :=
  (PrimaryGeometryAssembly.frequency ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper B n p,
    PrimaryGeometryAssembly.axial ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper B n p)

noncomputable def profileDomain (B N0 : ℕ) : Domain (Frequency × BandLabel) Slow :=
  PhysicalCopyBounds.copyBandDomain (fun (_ : Frequency) L => region B N0 L)
    (fun _ L => region_open B N0 L)

attribute [local simp] PhysicalCopyBounds.copyBandDomain

attribute [local simp] dite_eq_right

attribute [local simp] profileDomain

attribute [local simp] region

/-- The constants come from the original joint Prepared family before
selecting a physical label or a lattice copy. -/
theorem profile_jets : PolynomialJets (profileDomain B N0)
    (fun I p => profilePair B I.2.val.1 p) := by
  have hfg := (ActualPrimary.choice B N0).prepared.frequency_jets.pair
    (ActualPrimary.choice B N0).prepared.axial_jets
  constructor
  · intro I
    by_cases hI : I.2 ∈ ActualSignedExterior.labels B N0
    · let L : NativeLabel B N0 := ⟨I.2.val,I.2.property,hI⟩
      have hb := ActualSignedExterior.actualLabel_reference L
      change BaseChartJets.cellBand (ActualSignedExterior.actualLabel L).1 = I.2.val.1 at hb
      simpa [profileDomain, PhysicalCopyBounds.copyBandDomain, region, dite_eq_left hI,
        ActualSignedPhysicalBinding.domain, ActualParticularStageControls.reindexDomain,
        profilePair, hb, L] using (hfg.smooth (ActualSignedExterior.actualLabel L).1)
    · simp [dite_eq_right hI]
  · intro N
    obtain ⟨C,hC,m,hm⟩ := hfg.bound N
    refine ⟨C,hC,m,?_⟩
    intro I j hj p hp
    by_cases hI : I.2 ∈ ActualSignedExterior.labels B N0
    · let L : NativeLabel B N0 := ⟨I.2.val,I.2.property,hI⟩
      have hb := ActualSignedExterior.actualLabel_reference L
      change BaseChartJets.cellBand (ActualSignedExterior.actualLabel L).1 = I.2.val.1 at hb
      simpa [profileDomain, PhysicalCopyBounds.copyBandDomain, profilePair,
        PrimaryGeometryAssembly.domain, PrimaryGeometryAssembly.cellDomain, hb] using (hm (ActualSignedExterior.actualLabel L).1 j hj p (show p ∈ (PrimaryGeometryAssembly.domain ActualPrimary.nominal
            (ActualPrimary.choice B N0).prepared.N).carrier (ActualSignedExterior.actualLabel L).1 by
            simpa [profileDomain, PhysicalCopyBounds.copyBandDomain, region, dite_eq_left hI,
              ActualSignedPhysicalBinding.domain, ActualParticularStageControls.reindexDomain] using hp))
    · simp_all [dite_eq_right hI]

noncomputable def liftedSlow (x : LiftPoint) : Slow :=
  (PolarCharts.radius (PhysicalGraphBounds.liftXY x), PhysicalGraphBounds.liftZT x)

variable (s : ∀ l : Label B N0, (ActualSignedPhysicalBinding.nativeViews l).StateData)

theorem singleton_profiles (L : NativeLabel B N0) K (k : Frequency) (p : Slow) :
    ((ActualSignedPhysicalData.extendedCarrier (h := ActualPrimary.h)
        ((ActualSignedExterior.family s).singleton L) K k).F p,
      (ActualSignedPhysicalData.extendedCarrier (h := ActualPrimary.h)
        ((ActualSignedExterior.family s).singleton L) K k).G p) =
      if K = (L : BandLabel) then profilePair B K.val.1 p else 0 := by
  by_cases he : K = (L : BandLabel)
  · subst K
    have hm : (L : BandLabel) ∈ ((ActualSignedExterior.family s).singleton L).active := mem_singleton _
    simp [ite_true, ActualSignedPhysicalData.extendedCarrier, dite_eq_left hm]
    have hb := ActualSignedExterior.actualLabel_reference L
    change BaseChartJets.cellBand (ActualSignedExterior.actualLabel L).1 = L.val.1 at hb
    change profilePair B (BaseChartJets.cellBand (ActualSignedExterior.actualLabel L).1) p =
      profilePair B L.val.1 p
    rw [hb]
  · have hm : K ∉ ((ActualSignedExterior.family s).singleton L).active := by
      change K ∉ {(L : BandLabel)}
      simpa [mem_singleton_iff] using he
    simp [ite_eq_right he, ActualSignedPhysicalData.extendedCarrier, dite_eq_right hm,
      ActualSignedPhysicalData.carrier, Prod.zero_eq_mk]

/-- A single active branch uses the common joint constants; omitted
branches have identically zero carrier profiles. -/
theorem singleton_jets (L : NativeLabel B N0) :
    PolynomialJets (profileDomain B N0) (fun I p =>
      ((ActualSignedPhysicalData.extendedCarrier (h := ActualPrimary.h)
          ((ActualSignedExterior.family s).singleton L) I.2 I.1).F p,
        (ActualSignedPhysicalData.extendedCarrier (h := ActualPrimary.h)
          ((ActualSignedExterior.family s).singleton L) I.2 I.1).G p)) := by
  rw [(show (fun I p =>
      ((ActualSignedPhysicalData.extendedCarrier (h := ActualPrimary.h)
          ((ActualSignedExterior.family s).singleton L) I.2 I.1).F p,
        (ActualSignedPhysicalData.extendedCarrier (h := ActualPrimary.h)
          ((ActualSignedExterior.family s).singleton L) I.2 I.1).G p)) =
      (fun (I : Frequency × BandLabel) p => if I.2 = (L : BandLabel) then profilePair B I.2.val.1 p else 0) by
      funext I p
      exact singleton_profiles s L I.2 I.1 p)]
  constructor
  · intro I
    by_cases hI : I.2 = (L : BandLabel)
    · simpa [hI, ite_true] using (profile_jets (B := B) (N0 := N0)).smooth I
    · simp [ite_eq_right hI, ite_eq_right, contDiffOn_const]
  · intro N
    obtain ⟨C,hC,m,hm⟩ := (profile_jets (B := B) (N0 := N0)).bound N
    refine ⟨C,hC,m,?_⟩
    intro I j hj p hp
    by_cases hI : I.2 = (L : BandLabel)
    · simpa [ite_eq_left hI] using hm I j hj p hp
    · simp [ite_eq_right hI, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (zero_le_one.trans hC)
        (pow_nonneg (zero_le_one.trans ((profileDomain B N0).one_le_scale I)) m)

theorem closure_covers (L : NativeLabel B N0) K w
    (hw : w ∈ preterminal)
    (hc : PhysicalGraphBounds.physicalLift ActualPrimary.h K.val.1 w ∈
      closure (ActualSignedPhysicalData.primitiveCore ((ActualSignedExterior.family s).singleton L) K)) :
    ActualSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph ActualPrimary.h K.val.1 0 w) ∈
      region B N0 K := by
  by_cases he : K = (L : BandLabel)
  have liftedSlow_physical (n : ℕ) (w : ProblemStatement.SpaceTime) :
      liftedSlow (PhysicalGraphBounds.physicalLift ActualPrimary.h n w) =
        ActualSignedPhysicalData.nativeSlow (PhysicalMeanJetBounds.graph ActualPrimary.h n 0 w) := ActualSignedExterior.physicalLift_slow n w
  · subst K
    rw [(show region B N0 L = (ActualSignedPhysicalBinding.domain
   (ActualSignedExterior.actualLabel L)).carrier 0 by
        simp [region, dite_eq_left L.mem])]
    have hA := closure_minimal ((show ActualSignedPhysicalData.primitiveCore ((ActualSignedExterior.family s).singleton L) L ⊆
   liftedSlow ⁻¹' tsupport (PrimaryRepresentatives.nativeMask
   (BaseChartJets.cellBand (ActualSignedExterior.actualLabel L).1)
   (PrimaryGeometryAssembly.label ActualPrimary.nominal (ActualSignedExterior.actualLabel L).1).2) by
        rintro x ⟨hL,hm,_⟩
        exact ActualPrimary.spatialMask_native_support (ActualSignedExterior.actualLabel L).1 (liftedSlow x) hm))
      ((isClosed_tsupport _).preimage ((PolarCharts.radius_continuous.comp PhysicalGraphBounds.liftXY.continuous).prodMk
          PhysicalGraphBounds.liftZT.continuous : Continuous liftedSlow))
    have hB := hA hc
    rw [mem_preimage, liftedSlow_physical] at hB
    exact PrimaryGeometryAssembly.native_support_in_carrier ActualPrimary.nominal
      (ActualSignedExterior.actualLabel L).1
      ⟨hB, PhysicalMeanJetBounds.graph_time_pos ActualPrimary.h L.val.1 0 hw⟩
  · rw [(fun {K : BandLabel} (hne : K ≠ (L : BandLabel)) ↦ show ActualSignedPhysicalData.primitiveCore ((ActualSignedExterior.family s).singleton L) K = ∅ by
      apply eq_empty_iff_forall_notMem.2
      rintro x ⟨hK,_,_⟩
      exact hne (mem_singleton_iff.1 hK)) he, closure_empty] at hc
    exact hc.elim

/-- The actual homogeneous singleton interface needed by the physical
factory, with no extension or output-bound assumptions. -/
noncomputable def nativeProfiles (L : NativeLabel B N0) :
    ActualSignedPhysicalData.NativeProfiles (h := ActualPrimary.h)
      ((ActualSignedExterior.family s).singleton L) where
  region := region B N0
  region_open := region_open B N0
  jets := singleton_jets s L
  covers K w hw _ hc := closure_covers s L K w hw hc

/-- The actual assembled potential carrier retains the joint Prepared
bound, including the copy index and every physical label. -/
theorem potential_profiles_jets i :
    PolynomialJets (profileDomain B N0) (fun I p =>
      ((((ActualSignedExterior.family s).potentialCopies ActualPrimary.slots
          ActualPrimary.outgoing.data.h_pos.le i).carrier I.1 I.2).F p,
        (((ActualSignedExterior.family s).potentialCopies ActualPrimary.slots
          ActualPrimary.outgoing.data.h_pos.le i).carrier I.1 I.2).G p)) := by
  apply (profile_jets (B := B) (N0 := N0)).congr
  intro I p hp
  by_cases hI : I.2 ∈ ActualSignedExterior.labels B N0
  · have hA : I.2 ∈ (ActualSignedExterior.family s).active := hI
    have he := singleton_profiles s ⟨I.2.val,I.2.property,hI⟩ I.2 I.1 p
    simp [ite_true] at he
    simp [DependentSignedPhysicalFamily.Family.potentialCopies,
      DependentSignedPhysicalFamily.Family.assembled, DependentSignedPhysicalFamily.diagonal,
      DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hA]
    exact he.symm
  · simp_all [dite_eq_right hI]

theorem pressure_profiles_jets :
    PolynomialJets (profileDomain B N0) (fun I p =>
      ((((ActualSignedExterior.family s).pressureCopies ActualPrimary.slots
          ActualPrimary.outgoing.data.h_pos.le).carrier I.1 I.2).F p,
        (((ActualSignedExterior.family s).pressureCopies ActualPrimary.slots
          ActualPrimary.outgoing.data.h_pos.le).carrier I.1 I.2).G p)) := by
  apply (profile_jets (B := B) (N0 := N0)).congr
  intro I p hp
  by_cases hI : I.2 ∈ ActualSignedExterior.labels B N0
  · have hA : I.2 ∈ (ActualSignedExterior.family s).active := hI
    have he := singleton_profiles s ⟨I.2.val,I.2.property,hI⟩ I.2 I.1 p
    simp at he
    simp [DependentSignedPhysicalFamily.Family.pressureCopies,
      DependentSignedPhysicalFamily.Family.assembled, DependentSignedPhysicalFamily.diagonal,
      DependentSignedPhysicalFamily.Family.copyAt, dite_eq_left hA]
    exact he.symm
  · simp_all [dite_eq_right hI]

end NavierStokes.ActualSignedNativeProfiles
