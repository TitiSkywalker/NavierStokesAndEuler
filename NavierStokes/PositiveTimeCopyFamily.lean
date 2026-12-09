module

public import NavierStokes.LocalPhysicalCopyBounds
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations

@[expose] public section

/-!
# Positive lift-time localization of actual copy amplitudes

The gate changes only the amplitude outside positive lift time.  The physical
common lift has positive time exactly before terminal time, so all physical
copy fields and their ambient jets agree there with the original fields.
-/

noncomputable section

namespace NavierStokes.PositiveTimeCopyFamily

open Set Function Filter ProblemStatement PhysicalCopyBounds
open PhysicalWaveSum (WaveIndex commonLift preterminal)
open scoped Topology ContDiff BigOperators

abbrev LiftPoint := PhysicalGraphBounds.LiftPoint

def liftPast : Set LiftPoint := {x | 0 < x.1.1}

theorem liftPast_open : IsOpen liftPast :=
  isOpen_lt continuous_const continuous_fst.fst

/-- The carrier and gap are unchanged. Only the amplitude is extended by
zero outside positive native lift time. -/
noncomputable def gate {H : ℕ} {K : Type*} (f : CopyFamily H K) : CopyFamily H K := by
  classical
  exact {
    gap := f.gap
    carrier := f.carrier
    amplitude k I x := if x ∈ liftPast then f.amplitude k I x else 0 }

variable {H : ℕ} {K : Type*}

@[simp] theorem gate_gap (f : CopyFamily H K) : (gate f).gap = f.gap := rfl

@[simp] theorem gate_carrier (f : CopyFamily H K) : (gate f).carrier = f.carrier := rfl

theorem gate_amplitude_eq f (k : K) (I : WaveIndex H)
    {x} (hx : x ∈ liftPast) : (gate f).amplitude k I x = f.amplitude k I x := by
  simp [gate, ite_eq_left hx]

theorem gate_amplitude_ne_zero_iff f (k : K) (I : WaveIndex H)
    (x : LiftPoint) :
    (gate f).amplitude k I x ≠ 0 ↔ x ∈ liftPast ∧ f.amplitude k I x ≠ 0 := by simp [gate]

theorem gate_amplitude_support_subset f (k : K) (I : WaveIndex H) :
    support ((gate f).amplitude k I) ⊆ support (f.amplitude k I) := by simp [gate_amplitude_ne_zero_iff]

/-- The original closed copy cells still contain the gated amplitude. -/
noncomputable def gateCells {f : CopyFamily H K} (hc : SupportCells f) : SupportCells (gate f) where
  cells := hc.cells
  support I k := (gate_amplitude_support_subset f k I).trans (hc.support I k)

@[simp] theorem gateCells_cells {f : CopyFamily H K} (hc : SupportCells f) :
    (gateCells hc).cells = hc.cells := rfl

/-- Carrier bounds refer to the same carrier and the same cells. -/
noncomputable def gateCarrier {f : CopyFamily H K} (hc : SupportCells f) {a b h r0 : ℝ}
    (hb : CarrierBounds f hc a b h r0) : CarrierBounds (gate f) (gateCells hc) a b h r0 where
  region := hb.region
  open_region := hb.open_region
  jets := hb.jets
  contains := hb.contains

@[simp] theorem gateCarrier_region {f : CopyFamily H K} hc {a b h r0}
    (hb : CarrierBounds f hc a b h r0) : (gateCarrier hc hb).region = hb.region := rfl

section PhysicalFields

variable (f : CopyFamily H K) (a h r0 : ℝ)

theorem term_eq I k {w} (hw : w ∈ preterminal) :
    (gate f).term a h r0 I k w = f.term a h r0 I k w := by
  simp [CopyFamily.term, CopyFamily.copy, PhysicalWaveSum.WaveFamily.term,
    PhysicalWaveSum.globalWave, PhysicalWaveSum.commonWave, gate, ite_eq_left ((fun h (n d : ℕ) {w : SpaceTime} (hw : w ∈ preterminal) ↦ show commonLift h n d w ∈ liftPast by
        exact ((show commonLift h n d w ∈ liftPast ↔ w ∈ preterminal by
            change 0 < (commonLift h n d w).1.1 ↔ w.1 < 1
            have commonLift_time (h : ℝ) (n d : ℕ) (w : SpaceTime) :
                (commonLift h n d w).1.1 = (1 - w.1) / ChartScales.Q n := PhysicalGraphBounds.physicalChart_time h n w
            rw [commonLift_time, div_pos_iff_of_pos_right (ChartScales.Q_pos n), sub_pos])).2 hw) h I.1.val.1 (f.gap I.1) hw)]

theorem periodized_eq I {w} (hw : w ∈ preterminal) :
    (gate f).periodized a h r0 I w = f.periodized a h r0 I w := by
  apply tsum_congr
  intro k
  exact term_eq f a h r0 I k hw

theorem sum_eq {w} (hw : w ∈ preterminal) :
    (gate f).sum a h r0 w = f.sum a h r0 w := congrArg (fun g : WaveIndex H → ℂ => ∑ᶠ I, g I)
    (funext (fun I => periodized_eq f a h r0 I hw))

end PhysicalFields

section VectorFields

variable (f : Fin 3 → CopyFamily H K) (a h r0 : ℝ)

theorem vectorSum_eq {w} (hw : w ∈ preterminal) :
    vectorSum (fun i => gate (f i)) a h r0 w =
      vectorSum f a h r0 w := by
  simp [vectorSum, sum_eq (f _) a h r0 hw]

end VectorFields

end NavierStokes.PositiveTimeCopyFamily
