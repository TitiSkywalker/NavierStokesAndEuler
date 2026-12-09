module

public import NavierStokes.PositiveRepresentatives
public import NavierStokes.SlowBorelBase
public import Aesop.BuiltinRules
public import Init.BinderPredicates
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
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Real

@[expose] public section

/-!
# Actual similarity coordinates across the nonzero axial endpoint

At `t=1`, `z != 0`, the explicit positive root lies on the regular stable
branch.  The extension below is built from that branch and agrees with all
actual physical coordinate jets at every point with `t<1`.
-/

noncomputable section

namespace NavierStokes.EndpointCoordinates

open Set Filter Function
open scoped Topology ContDiff
open SimilarityCoordinates

abbrev PhysicalPoint := SimilarityProfile.PhysicalPoint
abbrev Chart := SlowBorelBase.Chart

/-- The positive solution of the zero-time similarity equation. -/
noncomputable def endpointRoot (a z : ℝ) : ℝ := (z ^ 2) ^ (1 - a)⁻¹

theorem endpointRoot_pos a {z} (hz : z ≠ 0) : 0 < endpointRoot a z :=
  rpow_pos_of_pos (sq_pos_of_ne_zero hz) _

theorem endpointRoot_power {a z} (ha1 : a < 1) :
    endpointRoot a z ^ (1 - a) = z ^ 2 := rpow_inv_rpow (sq_nonneg z) (sub_pos.2 ha1).ne'

theorem endpointRoot_equation {a z} (ha1 : a < 1) (hz : z ≠ 0) :
    forwardScalar a z (endpointRoot a z) = 0 := by
  rw [forwardScalar_factor (endpointRoot_pos a hz), endpointRoot_power ha1]
  ring

theorem endpointRoot_slope {a z} (ha1 : a < 1) (hz : z ≠ 0) :
    scalarSlope a z (endpointRoot a z) = 1 - a := by
  have hp := endpointRoot_pos a hz
  have he := endpointRoot_equation ha1 hz
  rw [scalarSlope, rpow_sub_one hp.ne']
  rw [show z ^ 2 * a * (endpointRoot a z ^ a / endpointRoot a z) =
      a * (z ^ 2 * endpointRoot a z ^ a) / endpointRoot a z by ring,
    (show z ^ 2 * endpointRoot a z ^ a = endpointRoot a z by
        dsimp [forwardScalar] at he
        linarith), mul_div_cancel_right₀ _ hp.ne']

theorem stableInverse_zeroTime {a z} (ha : 0 < a) (ha1 : a < 1) (hz : z ≠ 0) :
    PositiveRepresentatives.stableInverse a (0, z) = (endpointRoot a z, z) := by
  have he := PositiveRepresentatives.stableInverse_forwardMap ha.le ha1.le (show (endpointRoot a z, z) ∈ PositiveRepresentatives.stableSource a by
      refine ⟨endpointRoot_pos a hz, ?_⟩
      change 0 < scalarSlope a z (endpointRoot a z)
      rw [endpointRoot_slope ha1 hz]
      linarith)
  rwa [(Prod.ext (endpointRoot_equation ha1 hz) rfl : forwardMap a (endpointRoot a z, z) = (0, z))] at he

noncomputable def timeAxial (p : PhysicalPoint) : ℝ × ℝ := (1 - p.1, p.2.2)

noncomputable def domain (h : ℝ) : Set PhysicalPoint :=
  timeAxial ⁻¹' PositiveRepresentatives.stableTarget (2 * h)

noncomputable def qExtension (h : ℝ) (p : PhysicalPoint) : ℝ :=
  (PositiveRepresentatives.stableInverse (2 * h) (timeAxial p)).1

noncomputable def etaExtension (h : ℝ) (p : PhysicalPoint) : ℝ :=
  p.2.2 / qExtension h p ^ ((1 - 2 * h) / 2)

noncomputable def XExtension (h : ℝ) (p : PhysicalPoint) : ℝ := p.2.1 / qExtension h p

noncomputable def innerExtension (h : ℝ) (p : PhysicalPoint) : ℝ × ℝ :=
  (XExtension h p, etaExtension h p)

noncomputable def chartExtension (h : ℝ) (p : PhysicalPoint) : Chart :=
  (qExtension h p, innerExtension h p)

theorem timeAxial_smooth : ContDiff ℝ ∞ timeAxial :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd.snd

theorem domain_open h : IsOpen (domain h) :=
  (PositiveRepresentatives.stableTarget_open (2 * h)).preimage timeAxial_smooth.continuous

theorem endpoint_mem_domain {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    s {z} (hz : z ≠ 0) : (1, (s, z)) ∈ domain h := by
  change (1 - 1, z) ∈ PositiveRepresentatives.stableTarget (2 * h)
  simpa [sub_self] using (fun {a z : ℝ} (_ha : 0 < a) (ha1 : a < 1) (hz : z ≠ 0) ↦ show (0, z) ∈ PositiveRepresentatives.stableTarget a by
      refine ⟨(endpointRoot a z, z), ⟨endpointRoot_pos a hz, ?_⟩,
        Prod.ext (endpointRoot_equation ha1 hz) rfl⟩
      change 0 < scalarSlope a z (endpointRoot a z)
      rw [endpointRoot_slope ha1 hz]
      linarith) (by linarith : 0 < 2 * h)
    (by linarith : 2 * h < 1) hz

theorem past_mem_domain {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p.1 < 1) : p ∈ domain h := PositiveRepresentatives.positiveTime_mem_stableTarget (by linarith) (by linarith) (sub_pos.2 hp)

theorem qExtension_pos {h} {p} (hp : p ∈ domain h) : 0 < qExtension h p :=
  (PositiveRepresentatives.stableInverse_spec hp).1.1

theorem qExtension_smoothAt {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p ∈ domain h) : ContDiffAt ℝ ∞ (qExtension h) p :=
  ((PositiveRepresentatives.stableInverse_smoothAt (by linarith) (by linarith) hp).comp p
    timeAxial_smooth.contDiffAt).fst

theorem innerExtension_smoothAt {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p ∈ domain h) : ContDiffAt ℝ ∞ (innerExtension h) p := by
  have hq := qExtension_smoothAt hh hh1 hp
  have hA := qExtension_pos hp
  exact (contDiffAt_snd.fst.div hq hA.ne').prodMk
    (contDiffAt_snd.snd.div (hq.rpow_const_of_ne hA.ne') (rpow_pos_of_pos hA _).ne')

theorem chartExtension_smoothAt {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p ∈ domain h) : ContDiffAt ℝ ∞ (chartExtension h) p :=
  (qExtension_smoothAt hh hh1 hp).prodMk (innerExtension_smoothAt hh hh1 hp)

theorem chartExtension_smoothOn {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (chartExtension h) (domain h) :=
  fun _ hp => (chartExtension_smoothAt hh hh1 hp).contDiffWithinAt

theorem qExtension_endpoint {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    s {z} (hz : z ≠ 0) : qExtension h (1, (s, z)) = endpointRoot (2 * h) z := by grind [qExtension, timeAxial, sub_self, stableInverse_zeroTime]

theorem chartExtension_endpoint {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    s {z} (hz : z ≠ 0) :
    chartExtension h (1, (s, z)) =
      (endpointRoot (2 * h) z,
        (s / endpointRoot (2 * h) z, z / endpointRoot (2 * h) z ^ ((1 - 2 * h) / 2))) := by
  simp [chartExtension, innerExtension, XExtension, etaExtension, qExtension_endpoint hh hh1 s hz]

theorem qExtension_eq_physical {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p.1 < 1) : qExtension h p = SimilarityProfile.q h p := by grind [qExtension, timeAxial, SimilarityProfile.q, inverseMap, PositiveRepresentatives.stableInverse_eq_inverseMap, sub_pos]

theorem chartExtension_eq_physical {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p.1 < 1) : chartExtension h p = SlowBorelBase.physicalChart h p := by
  change (qExtension h p, (p.2.1 / qExtension h p, p.2.2 / qExtension h p ^ ((1 - 2 * h) / 2))) =
    (SimilarityProfile.q h p,
      (p.2.1 / SimilarityProfile.q h p, p.2.2 / SimilarityProfile.q h p ^ ((1 - 2 * h) / 2)))
  rw [qExtension_eq_physical hh hh1 hp]

noncomputable def lowerDomain (h c : ℝ) : Set PhysicalPoint :=
  domain h ∩ {p | c < qExtension h p}

theorem lowerDomain_open {h} (hh : 0 < h) (hh1 : h < 1 / 2) c :
    IsOpen (lowerDomain h c) := by
  apply isOpen_iff_mem_nhds.2
  intro p hp
  filter_upwards [((domain_open h).mem_nhds hp.1), ((qExtension_smoothAt hh hh1 hp.1).continuousAt.eventually (Ioi_mem_nhds hp.2))] with q hDq hqq
  exact ⟨hDq, hqq⟩

/-- An actual open neighborhood across the endpoint, with an explicit
positive lower bound. The bound applies to the physical coordinate on its
past portion and to the smooth extension throughout the neighborhood. -/
theorem endpoint_neighborhood {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    s {z} (hz : z ≠ 0) :
    ∃ U : Set PhysicalPoint, IsOpen U ∧ (1, (s, z)) ∈ U ∧ U ⊆ domain h ∧
      ContDiffOn ℝ ∞ (chartExtension h) U ∧
      0 < endpointRoot (2 * h) z / 2 ∧
      ∀ p ∈ U, endpointRoot (2 * h) z / 2 < qExtension h p ∧
        (p.1 < 1 → endpointRoot (2 * h) z / 2 < SimilarityProfile.q h p) := by
  let U := lowerDomain h (endpointRoot (2 * h) z / 2)
  have hq := endpointRoot_pos (2 * h) hz
  have hu : (1, (s, z)) ∈ U := by
    refine ⟨endpoint_mem_domain hh hh1 s hz, ?_⟩
    change endpointRoot (2 * h) z / 2 < qExtension h (1, (s, z))
    rw [qExtension_endpoint hh hh1 s hz]
    linarith
  refine ⟨U, lowerDomain_open hh hh1 _, hu, inter_subset_left,
    (chartExtension_smoothOn hh hh1).mono inter_subset_left, half_pos hq, ?_⟩
  intro p hp
  refine ⟨hp.2, fun ht => ?_⟩
  rw [← qExtension_eq_physical hh hh1 ht]
  exact hp.2

/-! ## The actual Cartesian chart used by the slow base -/

noncomputable def cartesianDomain (h : ℝ) : Set ProblemStatement.SpaceTime :=
  (fun z => AxisymmetricFields.profilePoint z.1 z.2) ⁻¹' domain h

noncomputable def cartesianExtension (h : ℝ) (z : ProblemStatement.SpaceTime) : Chart :=
  chartExtension h (AxisymmetricFields.profilePoint z.1 z.2)

theorem cartesianDomain_open h : IsOpen (cartesianDomain h) :=
  (domain_open h).preimage (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous

theorem cartesian_endpoint_mem {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x} (hx : x 2 ≠ 0) : (1, x) ∈ cartesianDomain h :=
  endpoint_mem_domain hh hh1 (AxisymmetricFields.radialEnergy x) hx

theorem cartesianExtension_smoothAt {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {z} (hz : z ∈ cartesianDomain h) :
    ContDiffAt ℝ ∞ (cartesianExtension h) z :=
  (chartExtension_smoothAt hh hh1 hz).comp z AxisymmetricFields.contDiff_profilePoint.contDiffAt

theorem cartesianExtension_smoothOn {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (cartesianExtension h) (cartesianDomain h) :=
  fun _ hz => (cartesianExtension_smoothAt hh hh1 hz).contDiffWithinAt

theorem cartesianExtension_pos {h} {z}
    (hz : z ∈ cartesianDomain h) : 0 < (cartesianExtension h z).1 := qExtension_pos hz

theorem cartesianExtension_endpoint {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x} (hx : x 2 ≠ 0) :
    cartesianExtension h (1, x) =
      (endpointRoot (2 * h) (x 2),
        (AxisymmetricFields.radialEnergy x / endpointRoot (2 * h) (x 2),
          x 2 / endpointRoot (2 * h) (x 2) ^ ((1 - 2 * h) / 2))) :=
  chartExtension_endpoint hh hh1 (AxisymmetricFields.radialEnergy x) hx

theorem cartesianExtension_eq_physical {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {z} (hz : z.1 < 1) :
    cartesianExtension h z = SlowBorelBase.cartesianChart h z :=
  chartExtension_eq_physical hh hh1 hz

theorem cartesian_endpoint_neighborhood {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x} (hx : x 2 ≠ 0) :
    ∃ U : Set ProblemStatement.SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧ U ⊆ cartesianDomain h ∧
      ContDiffOn ℝ ∞ (cartesianExtension h) U ∧
      0 < endpointRoot (2 * h) (x 2) / 2 ∧
      ∀ z ∈ U, endpointRoot (2 * h) (x 2) / 2 < (cartesianExtension h z).1 ∧
        (z.1 < 1 → endpointRoot (2 * h) (x 2) / 2 < (SlowBorelBase.cartesianChart h z).1) := by
  obtain ⟨V, hV, hxV, hVD, hA, hq, hb⟩ :=
    endpoint_neighborhood hh hh1 (AxisymmetricFields.radialEnergy x) hx
  let P := fun z : ProblemStatement.SpaceTime => AxisymmetricFields.profilePoint z.1 z.2
  refine ⟨P ⁻¹' V, hV.preimage (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous,
    hxV, fun z hz => hVD hz, ?_, hq, ?_⟩
  · exact (cartesianExtension_smoothOn hh hh1).mono (fun z hz => hVD hz)
  · intro z hz
    refine ⟨(hb (P z) hz).1, fun ht => ?_⟩
    rw [← cartesianExtension_eq_physical hh hh1 ht]
    exact (hb (P z) hz).1

/-! ## Smooth composition and genuine derivative transfer -/

end NavierStokes.EndpointCoordinates
