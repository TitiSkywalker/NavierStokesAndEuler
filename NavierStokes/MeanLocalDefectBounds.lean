module
public import NavierStokes.MeanLocalCoefficient
public import NavierStokes.MovingMomentBounds
public import NavierStokes.RankStateBounds
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Defect gain with coefficient bounds on the correcting potential support

The base coefficient estimates below are imposed only on the topological
support of the actual azimuthal potential. This includes the intervals
between the rank solver's bump supports. Differentiating that potential
does not enlarge its support, so these estimates suffice for every base
coefficient product in the exact radial remainder.
-/

noncomputable section

namespace NavierStokes.MeanLocalDefectBounds

open Set Filter WeightedClasses MeanIncrementBounds MeanLocalCoefficient
open scoped ContDiff Topology

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Only the radial and axial base coefficients occur after subtracting
the exact leading angular term. Smoothness remains a local physical
assumption; no growth estimate outside the potential support is imposed. -/
structure LocalBaseBounds (s : StripData D) (A : ℕ → Set D) (b : Triple D) : Prop where
  radial : LocalCoefficientBounds s A 1 b.radial
  axial : LocalCoefficientBounds s A 0 b.axial
  angular_smooth : SmoothOn s.domain b.angular

/-- Both stream components are supported in the potential support. No
support restriction on the separate angular increment is needed. -/
structure StreamSupport (s : StripData D) (A : ℕ → Set D) (h : Triple D) : Prop where
  radial : ∀ n, tsupport (h.radial n) ∩ s.domain ⊆ A n
  axial : ∀ n, tsupport (h.axial n) ∩ s.domain ⊆ A n

section Remainder

variable {s : StripData D} {A : ℕ → Set D} {o : Operators D} {κ H : ℝ}
    {b m h : Triple D} (ho : OperatorBounds s o κ) (hb : LocalBaseBounds s A b)
    (hs : StreamSupport s A h) (hm : CumulativeBounds s m)
    (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H)

end Remainder

section PotentialSupport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end PotentialSupport


open CorrectionState VariableGaugeMean LocalSignedRequest MovingMomentBounds
open DefectIncrementBounds

section Remainders

open DefectIncrementBounds

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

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

end RankDefect

end NavierStokes.MeanLocalDefectBounds
