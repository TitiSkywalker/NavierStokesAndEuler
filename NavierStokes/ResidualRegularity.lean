module

public import NavierStokes.ProblemStatement
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Order.Lemmas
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
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-!
# Regularity and locality of the concrete Navier--Stokes residual

All operators below are the ordinary derivatives in `ProblemStatement`.
The main regularity theorem is on an open spacetime domain; it does not
differentiate an unspecified extension through a time boundary.
-/

namespace NavierStokes.ResidualRegularity

noncomputable section

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Parameter-dependent spatial differentiation lowers regularity by one.
The output is the actual Fréchet derivative of each spatial slice. -/
theorem contDiffOn_space_fderiv {s} {g : SpaceTime → V}
    {m n} (hs : IsOpen s) (hg : ContDiffOn ℝ n g s)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z => fderiv ℝ (fun y => g (z.1, y)) z.2) s := by
  intro z hz
  exact (((hg.contDiffAt (hs.mem_nhds hz)).comp (z, z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd) : ContDiffAt ℝ n
      (Function.uncurry (fun w => fun y => g (w.1, y)))
      (z, z.2)).fderiv contDiffAt_snd hmn).contDiffWithinAt

/-- Parameter-dependent time differentiation lowers regularity by one. -/
theorem contDiffOn_time_fderiv {s} {g : SpaceTime → V}
    {m n} (hs : IsOpen s) (hg : ContDiffOn ℝ n g s)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z => fderiv ℝ (fun t => g (t, z.2)) z.1) s := by
  intro z hz
  exact (((hg.contDiffAt (hs.mem_nhds hz)).comp (z, z.1)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd) : ContDiffAt ℝ n
      (Function.uncurry (fun w => fun t => g (t, w.2)))
      (z, z.1)).fderiv contDiffAt_fst hmn).contDiffWithinAt

theorem contDiffOn_temporalDerivative {s} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => temporalDerivative u z.1 z.2) s :=
  (contDiffOn_time_fderiv hs hu (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_spatialDerivative {s} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => spatialDerivative u z.1 z.2) s :=
  contDiffOn_space_fderiv hs hu (by simp)

theorem contDiffOn_advection {s} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => advection u z.1 z.2) s :=
  (contDiffOn_spatialDerivative hs hu).clm_apply hu

theorem contDiffOn_pressureGradient {s} {p : PressureField}
    (hs : IsOpen s) (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun z => pressureGradient p z.1 z.2) s := by
  unfold pressureGradient
  apply ContDiffOn.sum
  intro i _
  exact ((contDiffOn_space_fderiv hs hp (by simp)).clm_apply contDiffOn_const).smul
    contDiffOn_const

theorem contDiffOn_spatialLaplacian {s} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => spatialLaplacian u z.1 z.2) s := by
  unfold spatialLaplacian
  apply ContDiffOn.sum
  intro i _
  exact (contDiffOn_space_fderiv hs ((contDiffOn_spatialDerivative hs hu).clm_apply contDiffOn_const : ContDiffOn ℝ ∞
      (fun z => spatialDerivative u z.1 z.2 (coordinateVector i)) s) (by simp)).clm_apply contDiffOn_const

/-- Jointly smooth velocity and pressure have a jointly smooth actual residual. -/
theorem contDiffOn_residual {s} {u : VelocityField} {p : PressureField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun z => navierStokesResidual u p z.1 z.2) s :=
  (((contDiffOn_temporalDerivative hs hu).add (contDiffOn_advection hs hu)).sub
    (contDiffOn_spatialLaplacian hs hu)).add (contDiffOn_pressureGradient hs hp)

/-! ## Exact spatial periods -/

/-- A spatial unit period passes to the actual derivative of the spatial
slice. No differentiability hypothesis is needed for this translation rule. -/
theorem space_fderiv_periods {g : SpaceTime → V} {times}
    (hg : UnitSpatialPeriodsOn times g) :
    UnitSpatialPeriodsOn times
      (fun z => fderiv ℝ (fun y => g (z.1, y)) z.2) := by
  intro t ht x i
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => g (t, y))
    (x := x) (coordinateVector i)
  rw [(show (fun y => g (t, y + coordinateVector i)) =
      (fun y => g (t, y)) by
      funext y
      exact hg t ht y i)] at hd
  exact hd.symm

/-- Time differentiation preserves spatial periods when the period identity
holds on an open neighborhood of the time being differentiated. -/
theorem temporalDerivative_periods {u : VelocityField} {times}
    (htimes : IsOpen times) (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (fun z => temporalDerivative u z.1 z.2) := by
  intro t ht x i
  exact congrArg (fun L : ℝ →L[ℝ] Space => L 1) (show (fun r => u (r, x + coordinateVector i)) =ᶠ[𝓝 t]
      (fun r => u (r, x)) by
      filter_upwards [htimes.mem_nhds ht] with r hr
      exact hu r hr x i).fderiv_eq

theorem advection_periods {u : VelocityField} {times}
    (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (fun z => advection u z.1 z.2) := by
  intro t ht x i
  exact congrArg₂ (fun L v => L v)
    (space_fderiv_periods hu t ht x i) (hu t ht x i)

theorem pressureGradient_periods {p : PressureField} {times}
    (hp : UnitSpatialPeriodsOn times p) :
    UnitSpatialPeriodsOn times (fun z => pressureGradient p z.1 z.2) := by
  intro t ht x i
  exact congrArg (fun L =>
    ∑ j, (L (coordinateVector j)) • coordinateVector j)
    (space_fderiv_periods hp t ht x i)

theorem spatialLaplacian_periods {u : VelocityField} {times}
    (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (fun z => spatialLaplacian u z.1 z.2) := by
  intro t ht x i
  unfold spatialLaplacian
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun L => L (coordinateVector j))
    (space_fderiv_periods (show UnitSpatialPeriodsOn times
      (fun z => spatialDerivative u z.1 z.2 (coordinateVector j)) by
        intro r hr y k
        exact congrArg (fun L => L (coordinateVector j))
          (space_fderiv_periods hu r hr y k)) t ht x i)

/-- The concrete residual has the same unit spatial periods as its inputs.
Openness is needed only to pass the period identity through time differentiation. -/
theorem residual_periods {u : VelocityField} {p : PressureField} {times}
    (htimes : IsOpen times) (hu : UnitSpatialPeriodsOn times u)
    (hp : UnitSpatialPeriodsOn times p) :
    UnitSpatialPeriodsOn times (fun z => navierStokesResidual u p z.1 z.2) := by
  intro t ht x i
  have hB := temporalDerivative_periods htimes hu t ht x i
  have hC := advection_periods hu t ht x i
  have hD := spatialLaplacian_periods hu t ht x i
  have hA := pressureGradient_periods hp t ht x i
  unfold navierStokesResidual
  dsimp at hB hC hD hA ⊢
  rw [hB, hC, hD, hA]

/-! ## Locality, without differentiability assumptions -/

theorem space_fderiv_congr {f g : SpaceTime → V} {z}
    (h : f =ᶠ[𝓝 z] g) :
    fderiv ℝ (fun y => f (z.1, y)) z.2 =
      fderiv ℝ (fun y => g (z.1, y)) z.2 := (h.comp_tendsto (continuousAt_const.prodMk continuousAt_id) : (fun y : Space => f (z.1, y)) =ᶠ[𝓝 z.2]
      (fun y : Space => g (z.1, y))).fderiv_eq

theorem time_fderiv_congr {f g : SpaceTime → V} {z}
    (h : f =ᶠ[𝓝 z] g) :
    fderiv ℝ (fun t => f (t, z.2)) z.1 =
      fderiv ℝ (fun t => g (t, z.2)) z.1 := (h.comp_tendsto (continuousAt_id.prodMk continuousAt_const) : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t : ℝ => g (t, z.2))).fderiv_eq

theorem temporalDerivative_congr {u v : VelocityField} {z}
    (h : u =ᶠ[𝓝 z] v) :
    temporalDerivative u z.1 z.2 = temporalDerivative v z.1 z.2 := by
  unfold temporalDerivative
  rw [time_fderiv_congr h]

theorem spatialDerivative_congr {u v : VelocityField} {z}
    (h : u =ᶠ[𝓝 z] v) :
    spatialDerivative u z.1 z.2 = spatialDerivative v z.1 z.2 :=
  space_fderiv_congr h

theorem advection_congr {u v : VelocityField} {z}
    (h : u =ᶠ[𝓝 z] v) : advection u z.1 z.2 = advection v z.1 z.2 := by
  unfold advection
  rw [spatialDerivative_congr h]
  exact congrArg (spatialDerivative v z.1 z.2) h.self_of_nhds

theorem pressureGradient_congr {p q : PressureField} {z}
    (h : p =ᶠ[𝓝 z] q) : pressureGradient p z.1 z.2 = pressureGradient q z.1 z.2 := by
  unfold pressureGradient
  rw [space_fderiv_congr h]

theorem spatialLaplacian_congr {u v : VelocityField} {z}
    (h : u =ᶠ[𝓝 z] v) : spatialLaplacian u z.1 z.2 = spatialLaplacian v z.1 z.2 := by
  unfold spatialLaplacian
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L => L (coordinateVector i))
    (space_fderiv_congr (show (fun w => spatialDerivative u w.1 w.2 (coordinateVector i)) =ᶠ[𝓝 z]
      (fun w => spatialDerivative v w.1 w.2 (coordinateVector i)) by
        filter_upwards [h.eventuallyEq_nhds] with w hw
        rw [spatialDerivative_congr hw]))

/-- Local agreement of the two inputs implies agreement of their concrete
residual at the point, including the iterated spatial derivative. -/
theorem residual_congr {u v : VelocityField} {p q : PressureField} {z}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    navierStokesResidual u p z.1 z.2 = navierStokesResidual v q z.1 z.2 := by
  unfold navierStokesResidual
  rw [temporalDerivative_congr hu, advection_congr hu,
    spatialLaplacian_congr hu, pressureGradient_congr hp]

theorem residual_eventuallyEq {u v : VelocityField} {p q : PressureField} {z}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    (fun w => navierStokesResidual u p w.1 w.2) =ᶠ[𝓝 z]
      (fun w => navierStokesResidual v q w.1 w.2) := by
  filter_upwards [hu.eventuallyEq_nhds, hp.eventuallyEq_nhds] with w huw hpw
  exact residual_congr huw hpw

theorem residual_eqOn {u v : VelocityField} {p q : PressureField} {s}
    (hs : IsOpen s) (hu : EqOn u v s) (hp : EqOn p q s) :
    EqOn (fun z => navierStokesResidual u p z.1 z.2)
      (fun z => navierStokesResidual v q z.1 z.2) s := by
  intro z hz
  apply residual_congr <;> filter_upwards [hs.mem_nhds hz] with w hw
  · exact hu hw
  · exact hp hw

/-- A local zero extension of velocity and pressure has zero residual. -/
theorem residual_eq_zero_of_eventually_zero {u : VelocityField} {p : PressureField}
    {z} (hu : u =ᶠ[𝓝 z] (fun _ => 0))
    (hp : p =ᶠ[𝓝 z] (fun _ => 0)) : navierStokesResidual u p z.1 z.2 = 0 := by
  simpa [zero_residual] using residual_congr hu hp

end

end NavierStokes.ResidualRegularity
