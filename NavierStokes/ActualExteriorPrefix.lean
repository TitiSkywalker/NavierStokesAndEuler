module

public import NavierStokes.MixedDiagonalResidual
public import NavierStokes.ActualCycleResidualBounds
public import NavierStokes.GaugeRadialResidualBounds
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import NavierStokes.PhysicalCurlCovariance
public import NavierStokes.TailGaugePotential

@[expose] public section

/-!
# Exterior identities for the actual finite physical prefixes

The assumptions concern the primitive potential, direct velocity, and
pressure stages on the genuine past exterior sublevel. Openness turns their
pointwise identities into the germs needed by the spatial curl. No global
support condition or final velocity identity is assumed.
-/

noncomputable section

namespace NavierStokes.ActualExteriorPrefix

open Set Filter ProblemStatement PhysicalWaveSum CorrectionInitialization
open scoped Topology BigOperators

/-- The open physical exterior on which the raw stages are constructed. -/
noncomputable def exteriorDomain (Nr : ℕ) : Set SpaceTime :=
  {w | w ∈ preterminal ∧ w ∉ ActualPolarCoverage.active} ∩
    CutStageEstimates.physicalSublevel ActualPrimary.h (ChartScales.Q Nr)

/-- Local primitive equality gives an ambient germ at every exterior point. -/
theorem eqOn_exterior_germ {V} {Nr} {f g : SpaceTime → V}
    (h : EqOn f g (exteriorDomain Nr)) {w} (hw : w ∈ exteriorDomain Nr) :
    f =ᶠ[𝓝 w] g := by
  filter_upwards [((show IsOpen (exteriorDomain Nr) by
      exact (show IsOpen {w | w ∈ preterminal ∧ w ∉ ActualPolarCoverage.active} by
          exact BaseResidual.chartedDomain_isOpen ActualPrimary.outgoing.data.h_pos
            ActualPrimary.outgoing.data.h_lt_half
            (show IsOpen {p | p.1 ∉ Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
              (NominalConeAssembly.activeRight ActualPrimary.nominal)} from
              (isClosed_Icc.preimage continuous_fst).isOpen_compl)).inter (CutStageEstimates.physicalSublevel_open
        ActualPrimary.outgoing.data.h_pos ActualPrimary.outgoing.data.h_lt_half _))).mem_nhds hw] with y hy
  exact h hy

/-- Primitive stage data on the valid exterior. The direct angular field
vanishes also at stage zero; the potential and pressure retain their actual
slow-base stage zero. -/
structure ExteriorStages (B Nr : ℕ) (A D : ℕ → VelocityField) (P : ℕ → PressureField) : Prop where
  potential_zero : EqOn (A 0)
    (TailGaugePotential.finalPotential ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B)
    (exteriorDomain Nr)
  potential_succ : ∀ k, EqOn (A (k + 1)) 0 (exteriorDomain Nr)
  direct_zero : ∀ k, EqOn (D k) 0 (exteriorDomain Nr)
  pressure_zero : EqOn (P 0)
    (FinalSlowBase.pressure ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B)
    (exteriorDomain Nr)
  pressure_succ : ∀ k, EqOn (P (k + 1)) 0 (exteriorDomain Nr)

section PrefixAlgebra

variable {V : Type*} [NormedAddCommGroup V]

theorem uncutPrefix_eqOn_first {A} {f : SpaceTime → V} {U}
    (h0 : EqOn (A 0) f U) (h : ∀ k, EqOn (A (k + 1)) 0 U) J :
    EqOn (DiagonalJetBounds.uncutPrefix A (J + 1)) f U := by
  intro w hw
  calc
    DiagonalJetBounds.uncutPrefix A (J + 1) w = A 0 w := by
      unfold DiagonalJetBounds.uncutPrefix
      apply Finset.sum_eq_single 0
      · intro k hk hk0
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        exact h l hw
      · aesop
    _ = f w := h0 hw

theorem uncutPrefix_eqOn_zero {A : ℕ → SpaceTime → V} {U}
    (h : ∀ k, EqOn (A k) 0 U) N :
    EqOn (DiagonalJetBounds.uncutPrefix A N) 0 U := by
  intro w hw
  unfold DiagonalJetBounds.uncutPrefix
  exact Finset.sum_eq_zero (fun k _ => h k hw)

end PrefixAlgebra

namespace ExteriorStages

variable {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField}
    (H : ExteriorStages B Nr A D P)

include H

/-- The exterior part of the physical realization required for each finite
cycle follows solely from the primitive stage identities. -/
theorem prefix_exterior J {w} (ht : w ∈ preterminal)
    (hq : physicalQ ActualPrimary.h w < ChartScales.Q Nr) (hout : w ∉ ActualPolarCoverage.active) :
    MixedDiagonalResidual.uncutVelocity A D J w =
        FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B w ∧
      DiagonalJetBounds.uncutPrefix P (J + 1) w =
        FinalSlowBase.pressure ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B w := by
  have hw := (fun {Nr : ℕ} {w : SpaceTime} ↦ show w ∈ exteriorDomain Nr ↔ w ∈ preterminal ∧
        physicalQ ActualPrimary.h w < ChartScales.Q Nr ∧ w ∉ ActualPolarCoverage.active by
      constructor
      · intro hw
        exact ⟨hw.1.1, hw.2.2, hw.1.2⟩
      · rintro ⟨ht, hq, hout⟩
        exact ⟨⟨ht, hout⟩, ht, hq⟩).2 ⟨ht, hq, hout⟩
  exact ⟨(show EqOn (MixedDiagonalResidual.uncutVelocity A D J)
   (FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B)
   (exteriorDomain Nr) by
      intro w hw
      change SpatialCurl.spatialCurl (DiagonalJetBounds.uncutPrefix A (J + 1)) w +
        DiagonalJetBounds.uncutPrefix D (J + 1) w = _
      rw [PhysicalCurlCovariance.spatialCurl_congr ((fun J {w : SpaceTime} (hw : w ∈ exteriorDomain Nr) ↦ show DiagonalJetBounds.uncutPrefix A (J + 1) =ᶠ[𝓝 w]
            TailGaugePotential.finalPotential ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B by
          exact eqOn_exterior_germ ((uncutPrefix_eqOn_first H.potential_zero H.potential_succ J : EqOn (DiagonalJetBounds.uncutPrefix A (J + 1))
           (TailGaugePotential.finalPotential ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B)
           (exteriorDomain Nr))) hw) J hw),
        (fun N ↦ (uncutPrefix_eqOn_zero H.direct_zero N : EqOn (DiagonalJetBounds.uncutPrefix D N) 0 (exteriorDomain Nr))) (J + 1) hw]
      simpa [Pi.zero_apply, add_zero] using
        TailGaugePotential.finalPotential_sameCurl ActualPrimary.certificate ActualPrimary.modulation
          ActualPrimary.upper B hw.1.1) hw, (uncutPrefix_eqOn_first H.pressure_zero H.pressure_succ J : EqOn (DiagonalJetBounds.uncutPrefix P (J + 1))
   (FinalSlowBase.pressure ActualPrimary.certificate ActualPrimary.modulation ActualPrimary.upper B)
   (exteriorDomain Nr)) hw⟩

end ExteriorStages

end NavierStokes.ActualExteriorPrefix
