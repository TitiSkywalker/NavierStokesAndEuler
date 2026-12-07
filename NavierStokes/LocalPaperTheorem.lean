module

public import NavierStokes.LocalScaleApproach
public import NavierStokes.LocalJetBounds
public import NavierStokes.LocalResidualFlatness
public import NavierStokes.LocalScheduleAngular
public import NavierStokes.LocalScheduleWitness
public import NavierStokes.LocalPaperDomain
public import NavierStokes.LocalPotentialRebundle
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude

@[expose] public section

/-!
# The local theorem, with all conclusions for the same fields

The finite-stage construction selects one schedule retaining all residual
orders. Its smooth endpoint extensions, angular asymptotic, and literal heat
exterior are then combined without choosing new fields for different clauses.
-/

noncomputable section

namespace NavierStokes.LocalPaper

open Set Filter ProblemStatement CorrectionInitialization
open scoped Topology ContDiff

/-- Uniform derivative bounds on compact spatial sets with scale bounded
above and separated from zero, up to the one-sided terminal boundary. -/
def UniformJetsOnScaleStrips {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : ℝ) (f : SpaceTime → V) : Prop :=
  ∀ K : Set Space, IsCompact K → ∀ c c' : ℝ, 0 < c → ∀ n : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ w : SpaceTime, w.1 < 1 → w.2 ∈ K →
      c ≤ PhysicalWaveSum.physicalQ h w → PhysicalWaveSum.physicalQ h w ≤ c' →
      ‖iteratedFDeriv ℝ n f w‖ ≤ C

/-- The paper's quantitative angular asymptotic at one fixed inner radius. -/
def AngularRayGrowth (h Xa : ℝ) (u : VelocityField) : Prop :=
  ∃ Xin : ℝ, 0 < Xin ∧ Xin < Xa ∧ ∃ e₀ C δ : ℝ,
    0 < e₀ ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ τ : ℝ, 0 < τ → τ < δ →
      |τ ^ CoordinateAlgebra.A h * u (1 - τ, BaseAngularGrowth.ray Xin τ) 1 - e₀| ≤
        C * τ ^ (2 * h)

/-- Every clause of the local theorem. Smoothness on all `t < 1` and compact
jet bounds on the nonsingular closed past are stronger than their restrictions
to the paper's local positive-scale domain. `AwayExtensions` records actual
smooth extensions, so the endpoint derivatives are compatible. -/
structure Properties (h qstar Xa Xext heatNormalization : ℝ)
    (A D u : VelocityField) (p : PressureField) : Prop where
  exponent_small : 0 < h ∧ h < 1 / 100
  scale_positive : 0 < qstar
  edges_ordered : 0 < Xa ∧ Xa < Xext
  potential_smooth : ContDiffOn ℝ ∞ A PhysicalWaveSum.preterminal
  direct_smooth : ContDiffOn ℝ ∞ D PhysicalWaveSum.preterminal
  velocity_smooth : ContDiffOn ℝ ∞ u PhysicalWaveSum.preterminal
  pressure_smooth : ContDiffOn ℝ ∞ p PhysicalWaveSum.preterminal
  direct_angular : ∃ b : DirectAngularDiagonal.Coefficient,
    EqOn D (DirectAngularDiagonal.angularField b) PhysicalWaveSum.preterminal
  decomposition : ∀ w : SpaceTime, w.1 < 1 →
    u w = SpatialCurl.spatialCurl A w + D w
  divergence_free : ∀ w : SpaceTime, w.1 < 1 → spatialDivergence u w.1 w.2 = 0
  potential_extensions : JointResidualLimits.AwayExtensions A
  direct_extensions : JointResidualLimits.AwayExtensions D
  pressure_extensions : JointResidualLimits.AwayExtensions p
  potential_jets_bounded : UniformJetsOnScaleStrips h A
  direct_jets_bounded : UniformJetsOnScaleStrips h D
  pressure_jets_bounded : UniformJetsOnScaleStrips h p
  residual_flatness : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → ∀ X : ℝ, 0 ≤ X →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ w : SpaceTime,
      w.1 < 1 → PhysicalWaveSum.physicalQ h w < δ →
      AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ h w ≤ X →
      ‖iteratedFDeriv ℝ m (fun z => navierStokesResidual u p z.1 z.2) w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ r
  exterior : ∀ w : SpaceTime, w.1 < 1 → PhysicalWaveSum.physicalQ h w < qstar →
    Xext ≤ AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ h w →
      A w = 0 ∧ D w = BaseExterior.heatVelocity heatNormalization h w ∧
      p w = BaseExterior.heatPressureField heatNormalization h w ∧
      navierStokesResidual u p w.1 w.2 = 0
  angular_growth : AngularRayGrowth h Xa u

end NavierStokes.LocalPaper
