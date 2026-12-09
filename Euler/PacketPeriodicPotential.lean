module

public import Euler.PacketPotentialRegularity
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
open AddCircle

@[expose] public section

/-! The literal angular vector potential on the periodic cylinder. -/

noncomputable section

namespace EulerPacketPeriodicPotential

open EulerSmoothLimit EulerPacketPiola EulerPacketAngularPotential EulerPacketCrossProduct
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  Set MeasureTheory
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

def field (m : Space → Space) (A : LiftDomain P → Space) (x : LiftDomain P) : Space :=
  liftIco P 0 (potential P (m x.1) (fun θ => A (x.1,(θ : AddCircle P)))) x.2

theorem field_cover m (A : LiftDomain P → Space)
    (hA : Continuous A)
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P))) = 0)
    z :
    field P m A (coveringMap P z) =
      coveringPotential P m (localFieldLift P A 0) z := by
  have hAc : Continuous (fun θ : ℝ => A (z.1,(θ : AddCircle P))) :=
    hA.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
  change liftIco P 0 (potential P (m z.1) (fun θ => A (z.1,(θ : AddCircle P))))
    (z.2 : AddCircle P) = _
  rw [(fun {E : Type} f (hf : Function.Periodic f P) ↦ show liftIco P 0 f = hf.lift by
      funext θ
      change f (equivIco P 0 θ) = hf.lift θ
      exact (hf.lift_coe (equivIco P 0 θ)).symm.trans
        (congrArg hf.lift (coe_equivIco (p := P) (a := 0) (y := θ)))) _ (potential_periodic P (m z.1) _ hAc ((fun y ↦ show Function.Periodic (fun θ : ℝ => A (y,(θ : AddCircle P))) P by
            intro θ
            change A (y,((θ+P : ℝ) : AddCircle P)) = A (y,(θ : AddCircle P))
            rw [coe_add_period]) z.1) (hmean z.1)), Function.Periodic.lift_coe]
  simp [coveringPotential, localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add]

theorem field_smooth m A
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0)
    (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P))) = 0)
    x : ContDiff ℝ ∞ (localFieldLift P (field P m A) x) := by
  have hAc := smoothField_continuous P A hA
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
  rw [(show x = coveringMap P (x.1,θ) by aesop), localFieldLift_cover]
  have he : localFieldLift P (field P m A) 0 = coveringPotential P m (localFieldLift P A 0) := by
    funext z
    simpa [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
      field_cover P m A hAc hmean z
  rw [he]
  exact (coveringPotential_contDiff P (le_of_lt (Fact.out : 0 < P)) m _ hm hnz (hA 0)).comp (contDiff_const.add contDiff_id)

/-- Angular integration preserves the compact spatial support of the input. -/
theorem field_compact m A
    (hA : HasCompactSupport A) : HasCompactSupport (field P m A) := by
  let K : Set Space := Prod.fst '' tsupport A
  apply HasCompactSupport.intro ((hA.image continuous_fst : IsCompact K).prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro x hx
  have hy : x.1 ∉ K := fun h => hx ⟨h,mem_univ _⟩
  apply (fun y (hy : ∀ θ : AddCircle P, A (y,θ)=0) θ ↦ show field P m A (y,θ)=0 by
      unfold field
      rw [(funext fun s => hy s : (fun s : ℝ => A (y,(s : AddCircle P))) = fun _ => 0), potential_zero]
      rfl) x.1 _ x.2
  intro θ
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact hy ⟨(x.1,θ),hs,rfl⟩

/-- The actual angular derivative of the genuine periodic potential. -/
theorem field_angle_derivative m A
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0)
    (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P))) = 0)
    x :
    fieldDerivative P (0,1) (field P m A) x = potentialMultiplier (m x.1) (A x) := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
  rw [(show x = coveringMap P (x.1,θ) by
      apply Prod.ext
      · rfl
      · exact hθ.symm)]
  unfold fieldDerivative
  rw [fderiv_localFieldLift_cover]
  rw [(show localFieldLift P (field P m A) 0 = coveringPotential P m (localFieldLift P A 0) by
      funext z
      simpa [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
        field_cover P m A (smoothField_continuous P A hA) hmean z)]
  simpa [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
    coveringPotential_angle_derivative P m _ (x.1,θ)
    ((hA 0).continuous.comp (continuous_const.prodMk continuous_id))
    ((coveringPotential_contDiff P (le_of_lt (Fact.out : 0 < P)) m _ hm hnz (hA 0)).differentiable
      (by simp) _)

end EulerPacketPeriodicPotential
