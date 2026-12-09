module

public import Euler.MeanTimeContinuousTranslation
public import Euler.MeanSpatialDerivative
public import Euler.ParameterSobolevLinear
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Fin

@[expose] public section

/-!
# Genuine classical spatial words have exactly the strong L² word norms

Each derivative of the canonical smooth representative is identified with
the corresponding actual L² translation derivative. Consequently finite
Hq sums and external ordered-word sums transfer with constant one, including
uniform time evaluation. There is no tensor-to-word radius conversion.
-/

noncomputable section

namespace EulerMeanClassicalWordBounds

open MeasureTheory Set ContinuousLinearMap Finset EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerMeanTimeContinuousTranslation EulerParameterWordGevrey
  EulerGevrey
open scoped ContDiff

variable {ι : Type*}

/-- The actual strong L² spatial derivative for an ordered word. -/
def ordinaryWord (directions : ι → Space) (u : L2) {n : ℕ} (w : Fin n → ι) : L2 :=
  wordDerivative directions (fun a => translation a u) w 0

@[simp] theorem ordinaryWord_zero directions u (w : Fin 0 → ι) :
    ordinaryWord directions u w = u := by simp [ordinaryWord, wordDerivative_zero, translation_zero]

/-- Adding a last direction is the genuine strong directional derivative. -/
theorem ordinaryWord_snoc (directions : ι → Space) u (hu : SmoothOrbit u)
    {n} (w : Fin n → ι) i :
    ordinaryWord directions u (snoc w i) =
      ordinaryWord directions (orbitDerivative u (directions i)) w := by
  unfold ordinaryWord
  simp only [wordDerivative_snoc directions _ hu w i 0, (funext (fun a => (orbitDerivative_translation u hu (directions i) a).symm) : directional directions (fun a => translation a u) i = fun a => translation a (orbitDerivative u (directions i)))]

/-- The translated strong word is the same actual word at any base point. -/
theorem ordinaryWord_translation directions u (hu : SmoothOrbit u)
    {n} (w : Fin n → ι) a :
    translation a (ordinaryWord directions u w) =
      wordDerivative directions (fun b => translation b u) w a := by
  induction n generalizing u with
  | zero => simp only [ordinaryWord_zero, wordDerivative_zero]
  | succ n ih =>
    rw [(show ordinaryWord directions u w = ordinaryWord directions (orbitDerivative u (directions (w (last n)))) (init w) by simpa only [snoc_init_self] using ordinaryWord_snoc directions u hu (init w) (w (last n))), ih _ (orbitDerivative_smooth u hu _) (init w)]
    simpa only [snoc_init_self, (funext (fun b => (orbitDerivative_translation u hu _ b).symm) : directional directions (fun b => translation b u) (w (last n)) =
        fun b => translation b (orbitDerivative u (directions (w (last n)))))] using
      (wordDerivative_snoc directions (fun b => translation b u) hu
        (init w) (w (last n)) a).symm

/-- Every strong word itself has the genuine smooth spatial orbit. -/
theorem ordinaryWord_smooth directions u (hu : SmoothOrbit u)
    {n} (w : Fin n → ι) : SmoothOrbit (ordinaryWord directions u w) := by
  change ContDiff ℝ ∞ _
  rw [(funext (ordinaryWord_translation directions u hu w) : (fun a => translation a (ordinaryWord directions u w)) =
      wordDerivative directions (fun a => translation a u) w)]
  exact wordDerivative_contDiff directions _ hu w

/-- Pointwise equality between the actual classical derivative word and the
canonical representative of the corresponding genuine strong L² derivative. -/
theorem representative_word directions u hu
    {n} (w : Fin n → ι) x :
    wordDerivative directions (representative u hu) w x =
      representative (ordinaryWord directions u w) (ordinaryWord_smooth directions u hu w) x := by
  induction n generalizing u with
  | zero => simp only [wordDerivative_zero, ordinaryWord_zero]
  | succ n ih =>
    rw [(show wordDerivative directions (representative u hu) w x =
        wordDerivative directions (directional directions (representative u hu) (w (last n))) (init w) x by
        simpa only [snoc_init_self] using wordDerivative_snoc directions (representative u hu)
          (representative_smooth u hu) (init w) (w (last n)) x), (funext (fderiv_representative_apply u hu _ ·) : directional directions (representative u hu) (w (last n)) =
        representative (orbitDerivative u (directions (w (last n)))) (orbitDerivative_smooth u hu _)), ih _ (orbitDerivative_smooth u hu _) (init w)]
    exact congrFun ((fun {u v : L2} h hu hv ↦ show representative u hu = representative v hv by
        subst v
        rfl) (show ordinaryWord directions u w =
        ordinaryWord directions (orbitDerivative u (directions (w (last n)))) (init w) by simpa only [snoc_init_self] using ordinaryWord_snoc directions u hu (init w) (w (last n))) _ _).symm x

/-- No integrability of classical derivatives is assumed: it follows from
the solved field's genuine smooth L² orbit. -/
theorem ordinaryWord_ae directions u hu
    {n} (w : Fin n → ι) :
    (ordinaryWord directions u w : Space → Space) =ᵐ[volume]
      wordDerivative directions (representative u hu) w :=
  (representative_ae _ (ordinaryWord_smooth directions u hu w)).trans
    (Filter.Eventually.of_forall (fun x => (representative_word directions u hu w x).symm))

theorem classicalWord_memLp directions u hu
    {n} (w : Fin n → ι) :
    MemLp (wordDerivative directions (representative u hu) w) 2 (volume : Measure Space) :=
  (Lp.memLp (ordinaryWord directions u w)).ae_eq (ordinaryWord_ae directions u hu w)

/-- The L² class of the literal classical derivative of the smooth representative. -/
def classicalWordLp (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) : L2 :=
  (classicalWord_memLp directions u hu w).toLp (wordDerivative directions (representative u hu) w)

@[simp] theorem classicalWordLp_eq directions u hu
    {n} (w : Fin n → ι) :
    classicalWordLp directions u hu w = ordinaryWord directions u w := by
  apply Lp.ext
  exact (classicalWord_memLp directions u hu w).coeFn_toLp.trans
    (ordinaryWord_ae directions u hu w).symm

variable [Fintype ι]

/-- The finite sum definition of the actual classical Hq seminorms. -/
def classicalBaseSize (directions : ι → Space) (q : ℕ) (u : L2) (hu : SmoothOrbit u) : ℝ :=
  ∑ k ∈ range (q+1), ∑ w : Fin k → ι, ‖classicalWordLp directions u hu w‖

theorem classicalBaseSize_eq (directions : ι → Space) q u hu :
    classicalBaseSize directions q u hu = baseSize directions q (fun a => translation a u) 0 := by
  simp only [classicalBaseSize, classicalWordLp_eq, ordinaryWord, baseSize, wordSum]

/-- Sum of actual classical Hq sizes of the external derivative fields.
`representative_word` identifies those fields with derivatives of the original representative. -/
def classicalBlockSize (directions : ι → Space) (q : ℕ) (u : L2) (hu : SmoothOrbit u) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ι, classicalBaseSize directions q (ordinaryWord directions u w)
    (ordinaryWord_smooth directions u hu w)

/-- Exact identification with the blocks used by the genuine inverse estimate. -/
theorem classicalBlockSize_eq (directions : ι → Space) q u hu n :
    classicalBlockSize directions q u hu n = block directions q (fun a => translation a u) n 0 := by
  unfold classicalBlockSize block
  apply sum_congr rfl
  intro w _
  simp only [classicalBaseSize_eq]
  exact congrArg (fun g => baseSize directions q g 0)
    (funext (ordinaryWord_translation directions u hu w))

end EulerMeanClassicalWordBounds
