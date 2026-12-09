module

public import NavierStokes.R3.ProblemStatement
public import NavierStokes.ResidualRegularity
public import NavierStokes.PeriodizeLatticeCover
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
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
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.PeriodicLocalization

@[expose] public section

/-!
# Navier--Stokes equations under spatial periodization

When the velocity, pressure, and force fit strictly within the fundamental
unit cube, their lattice copies are locally disjoint. At every spacetime
point the periodization agrees locally with a single translated field.
Ordinary derivatives, including the nonlinear advection term, therefore
preserve the whole-space equation at its original viscosity.
-/

noncomputable section

namespace NavierStokes.PeriodicLocalization

open ProblemStatement Set Filter
open scoped BigOperators Topology

variable {V : Type*} [NormedAddCommGroup V]

/-- A neighborhood of any translated inner cube contains only that copy. -/
theorem periodize_eventuallyEq_translate {r} {f : SpaceTime → V}
    (hf : SupportedInCube r f) {z} n
    (hz : z.2 - lattice n ∈ innerCube r) :
    periodize f =ᶠ[𝓝 z] translate f n := by
  filter_upwards [(((isOpen_innerCube r).preimage (continuous_snd.sub continuous_const)).mem_nhds hz : (fun w => w.2 - lattice n) ⁻¹' innerCube r ∈ 𝓝 z)] with w hw
  rw [← (fun t x ↦ show periodize f (t, x - lattice n) = periodize f (t, x) by
      simpa [sub_add_cancel] using
        (periodize_add_lattice f t (x - lattice n) n).symm) w.1 w.2]
  exact periodize_eq_on_innerCube hf hw w.1

variable [NormedSpace ℝ V]

/-- Spatial differentiation commutes with a fixed spatial translation,
including at points where the ordinary derivative is totalized. -/
theorem space_fderiv_translate (f : SpaceTime → V) n t x :
    fderiv ℝ (fun y => translate f n (t, y)) x =
      fderiv ℝ (fun y => f (t, y)) (x - lattice n) := by grind [translate, sub_eq_add_neg, fderiv_comp_add_right]

theorem spatialDerivative_translate (u : VelocityField) n
    t x :
    spatialDerivative (translate u n) t x = spatialDerivative u t (x - lattice n) :=
  space_fderiv_translate u n t x

/-- Locality for the equation at arbitrary viscosity. -/
theorem residual_viscosity_congr ν {u v : VelocityField} {p q : PressureField}
    {z} (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2 =
      NavierStokesR3.ProblemStatement.navierStokesResidual ν v q z.1 z.2 := by
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual
  rw [ResidualRegularity.temporalDerivative_congr hu,
    ResidualRegularity.advection_congr hu,
    ResidualRegularity.spatialLaplacian_congr hu,
    ResidualRegularity.pressureGradient_congr hp]

/-- Locality of incompressibility, with no time-boundary differentiation. -/
theorem spatialDivergence_congr {u v : VelocityField} {z}
    (hu : u =ᶠ[𝓝 z] v) : spatialDivergence u z.1 z.2 = spatialDivergence v z.1 z.2 := by
  simp [spatialDivergence, ResidualRegularity.spatialDerivative_congr hu]

/-- Lattice periodization preserves incompressibility on any set of times,
including a closed initial-time boundary. -/
theorem divergence_free_periodize {r} {u : VelocityField} {times : Set ℝ}
    (hu : SupportedInCube r u) (hr : r < 1 / 2)
    (hdiv : ∀ t ∈ times, ∀ x, spatialDivergence u t x = 0) :
    ∀ t ∈ times, ∀ x, spatialDivergence (periodize u) t x = 0 := by
  intro t ht x
  obtain ⟨n, hn⟩ := exists_lattice_near x
  rw [spatialDivergence_congr (periodize_eventuallyEq_translate hu (z := (t, x)) n (show x - lattice n ∈ innerCube r by
      intro i
      have := hn i
      linarith)),
    (fun u n
      t x ↦ show spatialDivergence (translate u n) t x = spatialDivergence u t (x - lattice n) by simp [spatialDivergence, spatialDerivative_translate])]
  exact hdiv t ht (x - lattice n)

/-- The actual lattice sums satisfy the same forced Navier--Stokes equation
at the same viscosity throughout every prescribed set of times. -/
theorem navier_stokes_periodize {r ν} {u f : VelocityField} {p : PressureField}
    {times : Set ℝ} (hu : SupportedInCube r u) (hp : SupportedInCube r p)
    (hf : SupportedInCube r f) (hr : r < 1 / 2)
    (hNS : ∀ t ∈ times, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x)) :
    ∀ t ∈ times, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν
        (periodize u) (periodize p) t x = periodize f (t, x) := by
  intro t ht x
  obtain ⟨n, hn⟩ := exists_lattice_near x
  have hx : x - lattice n ∈ innerCube r := by
    intro i
    have := hn i
    linarith
  rw [residual_viscosity_congr ν (periodize_eventuallyEq_translate hu (z := (t, x)) n hx) (periodize_eventuallyEq_translate hp (z := (t, x)) n hx), (fun ν u p
      n t x ↦ show NavierStokesR3.ProblemStatement.navierStokesResidual ν (translate u n) (translate p n) t x =
        NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t (x - lattice n) by
      have temporalDerivative_translate (u : VelocityField) (n : Lattice)
          (t : ℝ) (x : Space) :
          temporalDerivative (translate u n) t x = temporalDerivative u t (x - lattice n) := rfl
      simp [NavierStokesR3.ProblemStatement.navierStokesResidual,
        temporalDerivative_translate, (fun u n
          t x ↦ show advection (translate u n) t x = advection u t (x - lattice n) by simp [advection, spatialDerivative_translate, translate]),
        (fun u n
          t x ↦ show spatialLaplacian (translate u n) t x = spatialLaplacian u t (x - lattice n) by
            unfold spatialLaplacian
            simp [spatialDerivative_translate]
            apply Finset.sum_congr rfl
            intro i _
            simpa [sub_eq_add_neg] using
              congrArg (fun L => L (coordinateVector i)) (fderiv_comp_add_right (𝕜 := ℝ)
                  (f := fun y => spatialDerivative u t y (coordinateVector i))
                  (x := x) (-lattice n))), (fun p n
          t x ↦ show pressureGradient (translate p n) t x = pressureGradient p t (x - lattice n) by simp [pressureGradient, space_fderiv_translate])]), hNS t ht]
  exact (periodize_eventuallyEq_translate hf (z := (t, x)) n hx).self_of_nhds.symm

end NavierStokes.PeriodicLocalization
