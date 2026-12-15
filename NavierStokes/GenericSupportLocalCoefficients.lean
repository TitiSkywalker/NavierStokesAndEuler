module
public import NavierStokes.GenericSupportedPolynomial
public import NavierStokes.GenericJetRateAlgebra
public import NavierStokes.GenericRealizationBounds
public import NavierStokes.MixedFiniteBackground
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Differential polynomials with coefficients smooth only on factor supports

The literal coefficient is retained. At points outside the common factor
region the monomial has a zero germ, making its product smooth with every
jet zero even when the coefficient itself is singular or nonsmooth there.
-/

noncomputable section

namespace NavierStokes.GenericDifferentialPolynomial

open Set Filter DiagonalResidual
open scoped Topology ContDiff BigOperators

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {l : Filter D} {q : D → ℝ} {U S : Set D}

namespace SupportedPolynomial

variable {ι : Type*}

end SupportedPolynomial

end NavierStokes.GenericDifferentialPolynomial
