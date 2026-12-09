module

public import Euler.LpBochnerRealization
public import Euler.TensorCoordinateEnergyBound
public import Euler.DivCurlRecovery
public import Euler.LpSmoothField
public import Aesop.BuiltinRules
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.List.OfFn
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
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Euler.LpFiniteTensorReconstruction
open Finset

@[expose] public section

/-! Recover the actual all-order L² Fréchet tensors from scalar coordinate
derivatives. The derivative hypotheses used here are consequences of compact
vorticity, ordinary smoothness, and finite velocity energy. -/

noncomputable section


namespace EulerComparatorRecovery

open MeasureTheory EulerSmoothLimit EulerVectorCalculus EulerMeanHarmonic
  EulerLpTranslation EulerLpFiniteTensor EulerMeanCutoffCurl
open scoped ContDiff Topology

/-- List coordinate derivatives agree with the ordinary Fréchet tensor
evaluated on the corresponding sequence of coordinate directions. -/
theorem iteratedFDeriv_coordinate_word n w
    h (hh : ContDiff ℝ ∞ h) x :
    iteratedFDeriv ℝ n h x (fun i => direction (w i)) =
      wordDerivative (List.ofFn w) h x := by
  induction n generalizing x with
  | zero => simp [wordDerivative]
  | succ n ih =>
    rw [(((hh.iteratedFDeriv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt : DifferentiableAt ℝ (iteratedFDeriv ℝ n h) x).iteratedFDeriv_succ_apply_left']
    rw [(show (fun y => iteratedFDeriv ℝ n h y
        (Fin.tail (fun i => direction (w i)))) = wordDerivative (List.ofFn (Fin.tail w)) h by
        funext y
        exact ih (Fin.tail w) y), List.ofFn_succ]
    rfl

/-- Coordinate projection commutes with the actual iterated Fréchet derivative. -/
theorem iteratedFDeriv_component n (u : Space → Space)
    (hu : ContDiff ℝ ∞ u) x m j :
    iteratedFDeriv ℝ n (u · j) x m = (iteratedFDeriv ℝ n u x m) j := congrArg (fun A : Space [×n]→L[ℝ] ℝ => A m) ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).iteratedFDeriv_comp_left
      (hu.contDiffAt (x := x)) (i := n) (by simp))

/-- Smooth finite-energy divergence-free velocity with compact vorticity
has all its actual Fréchet derivatives in L². -/
theorem iteratedFDeriv_memLp_of_curl_compact u
    (hu : ContDiff ℝ ∞ u) (hL2 : MemLp u 2 volume)
    (hdiv : ∀ x, divergence u x = 0) (hc : HasCompactSupport (vectorCurl u))
    n : MemLp (iteratedFDeriv ℝ n u) 2 volume := by
  simpa [Function.comp_def, tensorReassembly_coordinates] using ((tensorReassembly (V := Space) n).comp_memLp' (show MemLp (fun x => tensorCoordinates n (iteratedFDeriv ℝ n u x)) 2 volume by
      apply MemLp.of_eval
      intro w
      exact (fun u
        hu (hL2 : MemLp u 2 volume)
        (hdiv : ∀ x, divergence u x = 0) (hc : HasCompactSupport (vectorCurl u))
        n (w : Fin n → Fin 3) ↦ show MemLp (fun x => iteratedFDeriv ℝ n u x (fun i => direction (w i))) 2 volume by
          apply MemLp.of_eval_piLp
          intro j
          rw [(show (fun x => (iteratedFDeriv ℝ n u x (fun i => direction (w i))) j) =
              wordDerivative (List.ofFn w) (u · j) by
              funext x
              rw [← iteratedFDeriv_component n u hu x _ j]
              exact iteratedFDeriv_coordinate_word n w _ ((contDiff_piLp 2).1 hu j) x)]
          exact component_wordDerivative_memLp u hu hL2 hdiv hc j (List.ofFn w)) u hu hL2 hdiv hc n w))

/-- The derivative class used by the development follows from ordinary
smoothness, finite energy, solenoidality, and compact vorticity. -/
def smoothL2Field_of_curl_compact (u : Space → Space)
    (hu : ContDiff ℝ ∞ u) (hL2 : MemLp u 2 volume)
    (hdiv : ∀ x, divergence u x = 0) (hc : HasCompactSupport (vectorCurl u)) :
    SmoothL2Field Space where
  field := u
  smooth := hu
  integrable := iteratedFDeriv_memLp_of_curl_compact u hu hL2 hdiv hc

/-- Uniform bounds for scalar coordinate-word energies yield uniform L²
norms of the actual Fréchet tensors over an arbitrary parameter set. -/
theorem jetLp_norm_uniform_of_coordinate_energy {ι : Type*}
    (A : ι → SmoothL2Field Space)
    (henergy : ∀ (j : Fin 3) (word : List (Fin 3)), ∃ B,
      ∀ t, (∫ x, wordDerivative word ((A t).field · j) x ^ 2) ≤ B)
    n : ∃ M, ∀ t, ‖(A t).jetLp n‖ ≤ M := by
  choose B hB using fun w j => henergy j (List.ofFn w)
  let C : ℝ := ‖tensorReassembly (V := Space) n‖ ^ 2 *
    ∑ w : Fin n → Fin 3, ∑ j, B w j
  refine ⟨Real.sqrt (max C 0), fun t => ?_⟩
  apply (Real.le_sqrt (norm_nonneg _) (le_max_right C 0)).2
  apply le_trans _ (le_max_left C 0)
  rw [(fun (A : SmoothL2Field Space) n ↦ show ‖A.jetLp n‖ ^ 2 = ∫ x, ‖iteratedFDeriv ℝ n A.field x‖ ^ 2 by
      rw [EulerLpBochnerRealization.norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [(A.integrable n).coeFn_toLp] with x hx
      exact congrArg (fun v => ‖v‖ ^ 2) hx)]
  apply ((fun (F : Space → (Space [×n]→L[ℝ] Space)) (hF : MemLp F 2 volume) ↦ show (∫ x, ‖F x‖ ^ 2) ≤ ‖tensorReassembly (V := Space) n‖ ^ 2 *
   ∑ w : Fin n → Fin 3, ∑ j,
   ∫ x, (F x (fun i => direction (w i)) j) ^ 2 by
      have hA (w : Fin n → Fin 3) (j : Fin 3) :
          Integrable (fun x => (F x (fun i => direction (w i)) j) ^ 2) := ((((tensorCoordinates (V := Space) n).comp_memLp' hF).eval w).eval_piLp j).integrable_sq
      have hC (w : Fin n → Fin 3) : Integrable
          (fun x => ∑ j, (F x (fun i => direction (w i)) j) ^ 2) :=
        integrable_finsetSum univ (fun j _ => hA w j)
      calc
        (∫ x, ‖F x‖ ^ 2) ≤ ∫ x, ‖tensorReassembly (V := Space) n‖ ^ 2 *
            ∑ w : Fin n → Fin 3, ∑ j,
              (F x (fun i => direction (w i)) j) ^ 2 :=
          integral_mono ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF)
            ((integrable_finsetSum univ (fun w _ => hC w)).const_mul _)
            (fun x => tensor_norm_sq_le_coordinate_energy n (F x))
        _ = _ := by
          simp only [integral_const_mul, integral_finsetSum univ (fun w _ => hC w)]
          congr 1
          apply sum_congr rfl
          intro w _
          exact integral_finsetSum univ (fun j _ => hA w j)) _ ((A t).integrable n)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro w _
  apply sum_le_sum
  intro j _
  rw [(show (fun x => (iteratedFDeriv ℝ n (A t).field x
      (fun i => direction (w i)) j) ^ 2) =
      (fun x => wordDerivative (List.ofFn w) ((A t).field · j) x ^ 2) by
      funext x
      rw [← iteratedFDeriv_component n (A t).field (A t).smooth x _ j,
        iteratedFDeriv_coordinate_word n w _ ((contDiff_piLp 2).1 (A t).smooth j) x])]
  exact hB w j t

end EulerComparatorRecovery
