module

public import NavierStokes.ProblemStatement
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Topology.Algebra.Module.PerfectSpace
public import Mathlib.Topology.Perfect
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The physical Euclidean curl

All derivatives in this file are genuine Fréchet derivatives on the Euclidean
space used in `ProblemStatement`. In particular, mixed-partial symmetry is
proved from C² regularity, rather than assumed for formal derivative symbols.
-/

noncomputable section

namespace NavierStokes.SpatialCurl

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

/-- The `(j,i)` entry of a spatial derivative. -/
def derivativeEntry (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ Space (coordinateVector i))

@[simp] theorem derivativeEntry_apply i j L :
    derivativeEntry i j L = (L (coordinateVector i)) j := rfl

/-- The usual antisymmetric part of a Jacobian, identified with a vector. -/
def curlLinear : (Space →L[ℝ] Space) →L[ℝ] Space :=
  (derivativeEntry 1 2 - derivativeEntry 2 1).smulRight (coordinateVector 0) +
  (derivativeEntry 2 0 - derivativeEntry 0 2).smulRight (coordinateVector 1) +
  (derivativeEntry 0 1 - derivativeEntry 1 0).smulRight (coordinateVector 2)

section

attribute [local simp] coordinateVector

@[simp] theorem curlLinear_apply_zero L :
    (curlLinear L) 0 = (L (coordinateVector 1)) 2 - (L (coordinateVector 2)) 1 := by
  simp [curlLinear]

@[simp] theorem curlLinear_apply_one L :
    (curlLinear L) 1 = (L (coordinateVector 2)) 0 - (L (coordinateVector 0)) 2 := by
  simp [curlLinear]

@[simp] theorem curlLinear_apply_two L :
    (curlLinear L) 2 = (L (coordinateVector 0)) 1 - (L (coordinateVector 1)) 0 := by
  simp [curlLinear]

end

/-- Curl of a potential on physical Euclidean three-space. -/
def curl (A : Space → Space) (x : Space) : Space := curlLinear (fderiv ℝ A x)

/-- Curl taken only in space, with the physical time held fixed. -/
def spatialCurl (A : VelocityField) : VelocityField :=
  fun z => curl (fun y => A (z.1, y)) z.2

/-- Actual mixed-partial symmetry, obtained from Schwarz's theorem. -/
theorem mixed_partial_symmetry {A : Space → Space} {x}
    (hA : ContDiffAt ℝ 2 A x) i j :
    fderiv ℝ (fderiv ℝ A) x (coordinateVector i) (coordinateVector j) =
      fderiv ℝ (fderiv ℝ A) x (coordinateVector j) (coordinateVector i) := (hA.isSymmSndFDerivAt (by simp)).eq (coordinateVector i) (coordinateVector j)

/-- Differentiating the curl is applying a fixed continuous linear map to
the actual second derivative of its potential. -/
theorem fderiv_curl {A} {x}
    (hA : ContDiffAt ℝ 2 A x) :
    fderiv ℝ (curl A) x = curlLinear.comp (fderiv ℝ (fderiv ℝ A) x) := (curlLinear.hasFDerivAt.comp x ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) : DifferentiableAt ℝ (fderiv ℝ A) x).hasFDerivAt).fderiv

/-- Divergence of curl is zero for every C² potential at the point in question. -/
theorem divergence_curl {A} {x}
    (hA : ContDiffAt ℝ 2 A x) :
    (∑ i, (fderiv ℝ (curl A) x (coordinateVector i)) i) = 0 := by simp_all [fderiv_curl hA, Fin.sum_univ_three, ContinuousLinearMap.comp_apply, curlLinear_apply_zero, curlLinear_apply_one, curlLinear_apply_two, fderiv_curl, mixed_partial_symmetry]

theorem contDiffAt_spatialCurl {A : VelocityField} {z} {m n}
    (hA : ContDiffAt ℝ n A z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (spatialCurl A) z := curlLinear.contDiff.comp_contDiffAt z ((hA.comp (z, z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd) : ContDiffAt ℝ n (fun p : SpaceTime × Space => A (p.1.1, p.2)) (z, z.2)).fderiv contDiffAt_snd hmn : ContDiffAt ℝ m
      (fun w : SpaceTime => fderiv ℝ (fun y : Space => A (w.1, y)) w.2) z)

/-- Relative spacetime regularity suffices even at the endpoint of a time
interval, since the spatial derivative is taken on all of space. -/
theorem contDiffOn_spatialCurl {A : VelocityField} {times}
    {m n} (hA : ContDiffOn ℝ n A (times ×ˢ (univ : Set Space)))
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (spatialCurl A) (times ×ˢ (univ : Set Space)) := by
  intro z hz
  exact (show ContDiffWithinAt ℝ m
      (fun w => fderiv ℝ (fun y => A (w.1, y)) w.2)
      (times ×ˢ (univ : Set Space)) z by simpa [fderivWithin_univ] using ((show ContDiffWithinAt ℝ n
          (fun p => A (p.1.1, p.2))
          ((times ×ˢ (univ : Set Space)) ×ˢ (univ : Set Space)) (z, z.2) by
            apply (hA z hz).comp (z, z.2)
              (contDiff_fst.fst.prodMk contDiff_snd).contDiffWithinAt
            intro p hp
            exact ⟨hp.1.1, mem_univ _⟩).fderivWithin contDiffWithinAt_snd uniqueDiffOn_univ hmn hz (by simp) : ContDiffWithinAt ℝ m
      (fun w => fderivWithin ℝ (fun y => A (w.1, y)) univ w.2)
      (times ×ˢ (univ : Set Space)) z)).continuousLinearMap_comp curlLinear

theorem contDiff_spatialSlice {A : VelocityField} {times} {n}
    (hA : ContDiffOn ℝ n A (times ×ˢ (univ : Set Space)))
    {t} (ht : t ∈ times) : ContDiff ℝ n (fun x => A (t, x)) :=
  hA.comp_contDiff (contDiff_const.prodMk contDiff_id) (⟨ht, mem_univ ·⟩)

theorem spatialDivergence_spatialCurl_on {A : VelocityField} {times}
    (hA : ContDiffOn ℝ 2 A (times ×ˢ (univ : Set Space)))
    {t} (ht : t ∈ times) x :
    spatialDivergence (spatialCurl A) t x = 0 := (fun (hA : ContDiffAt ℝ 2 (fun y : Space => A (t, y)) x) ↦ show spatialDivergence (spatialCurl A) t x = 0 by
      change (∑ i : Fin 3,
        (fderiv ℝ (curl (fun y : Space => A (t, y))) x (coordinateVector i)) i) = 0
      exact divergence_curl hA) (contDiff_spatialSlice hA ht).contDiffAt

/-- Equality of potentials on a neighborhood gives equality of their curls. -/
theorem curl_eq_of_eventuallyEq {A B} {x}
    (h : A =ᶠ[𝓝 x] B) : curl A x = curl B x := by
  unfold curl
  rw [h.fderiv_eq]

theorem spatialCurl_periodic {A : VelocityField} {times}
    (hA : UnitSpatialPeriodsOn times A) : UnitSpatialPeriodsOn times (spatialCurl A) := by
  intro t ht x i
  exact (fun {A : Space → Space} {a : Space}
      (h : ∀ x, A (x + a) = A x) ↦ show ∀ x, curl A (x + a) = curl A x by
      intro x
      unfold curl
      congr 1
      rw [← fderiv_comp_add_right a]
      exact congrArg (fun f => fderiv ℝ f x) (funext h)) (hA t ht · i) x

@[simp] theorem curl_zero x : curl (fun _ => (0 : Space)) x = 0 := by
  simp [curl]

/-- Taking a curl cannot enlarge closed spatial support. -/
theorem tsupport_curl_subset A : tsupport (curl A) ⊆ tsupport A := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  exact hx ((fun {A : Space → Space} {x : Space}
      (hx : x ∉ tsupport A) ↦ show curl A x = 0 by simp [curl, fderiv_of_notMem_tsupport ℝ hx]) h)

theorem tsupport_curl_cutoff_subset (χ : Space → ℝ) (A : Space → Space) :
    tsupport (curl (fun y => χ y • A y)) ⊆ tsupport χ :=
  (tsupport_curl_subset _).trans (tsupport_smul_subset_left χ A)

end NavierStokes.SpatialCurl
