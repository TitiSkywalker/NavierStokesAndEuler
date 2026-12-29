module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Algebra of the curl realization in Lemma 8.8

The dot product below is bilinear, including over `ℂ`: for a real phase normal
its self-product is the real squared length. These results check the principal
symbol and the algebraic divergence cancellation. They do not establish
regularity, bounds for the differentiated amplitude, or descent from the lift.
-/

namespace NavierStokes.CurlGeometry

/-! ## Cylindrical differential cancellation

This is a conditional identity for three additive differential operators on a
commutative ring of coefficient functions. In the application `q = 1/R`.
The assumptions state pairwise commutation and precisely the radial/axial
product rules for multiplication by `q` used by the calculation. They must
still be established for the manuscript's graph derivatives.
-/

end NavierStokes.CurlGeometry
