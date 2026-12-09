module

public import Euler.OrdinaryEulerEndpoint
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SizeOf

@[expose] public section

/-! The maximal positive horizon of a fixed ordinary Euler datum.
Existence below the supremum and failure above it follow from restriction;
membership of the endpoint is deliberately left to a continuation theorem. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field

def HasEulerEvolution (A : SmoothL2Field Space) (T : ℝ) : Prop :=
  ∃ hT : 0 < T, ∃ U : Evolution T hT.le, U.velocity ⟨0,le_rfl,hT.le⟩=A

theorem HasEulerEvolution.restrict {A} {T}
    (h : HasEulerEvolution A T) S (hS : 0 < S) (hST : S ≤ T) :
    HasEulerEvolution A S := by
  obtain ⟨hT,U,hU⟩ := h
  exact ⟨hS,U.restrictTime S hS.le hST,hU⟩

/-- A compatible family of smooth solutions on every strictly shorter
positive interval, with no solution on any longer interval. -/
structure FiniteLifespan (A : SmoothL2Field Space) where
  duration : ℝ
  duration_pos : 0 < duration
  shorter : ∀ S, 0 < S → S < duration → HasEulerEvolution A S
  maximal : ∀ S, duration < S → ¬ HasEulerEvolution A S

theorem exists_finite_lifespan A B (hB : 0 < B)
    (hlocal : ∃ T, HasEulerEvolution A T) (hfail : ¬ HasEulerEvolution A B) :
    ∃ L : FiniteLifespan A, L.duration ≤ B := by
  let times : Set ℝ := {T | HasEulerEvolution A T}
  have hne : times.Nonempty := hlocal
  have hA : ∀ T ∈ times, T ≤ B := fun T hT => (((fun {A : SmoothL2Field Space} {T B : ℝ}
      (h : HasEulerEvolution A T) (hB : 0 < B) (hfail : ¬ HasEulerEvolution A B) ↦ show T < B by
      by_contra hn
      exact hfail (h.restrict B hB (le_of_not_gt hn))) hT) hB hfail).le
  have hC : BddAbove times := ⟨B,hA⟩
  refine ⟨{
    duration := sSup times
    duration_pos := (show 0 < sSup times by
        obtain ⟨T,hT⟩ := hlocal
        exact hT.choose.trans_le (le_csSup hC hT))
    shorter := ?_
    maximal := ?_ },csSup_le hne hA⟩
  · intro S hS hST
    obtain ⟨T,hT,hD⟩ := exists_lt_of_lt_csSup hne hST
    exact hT.restrict S hS hD.le
  · intro S hST hS
    exact (not_le_of_gt hST) (le_csSup hC hS)

namespace FiniteLifespan

variable {A : SmoothL2Field Space} (L : FiniteLifespan A)

def evolution (S : ℝ) (hS : 0 < S) (hST : S < L.duration) : Evolution S hS.le :=
  (L.shorter S hS hST).choose_spec.choose

theorem evolution_initial S hS hST :
    (L.evolution S hS hST).velocity ⟨0,le_rfl,hS.le⟩=A :=
  (L.shorter S hS hST).choose_spec.choose_spec

theorem evolution_agrees S T hS hT
    hSL (hTL : T < L.duration) (hST : S ≤ T)
    (t : Icc (0 : ℝ) S) :
    (L.evolution T hT hTL).velocity ⟨t,t.property.1,t.property.2.trans hST⟩=
        (L.evolution S hS hSL).velocity t ∧
      (L.evolution T hT hTL).pressureForce ⟨t,t.property.1,t.property.2.trans hST⟩=
        (L.evolution S hS hSL).pressureForce t :=
  endpoint_matches_partial (L.evolution T hT hTL) A (L.evolution_initial T hT hTL)
    S hS hST (L.evolution S hS hSL) (L.evolution_initial S hS hSL) t

theorem endpoint_of_bounded_gradient G
    (hG : ∀ S (hS : 0 < S) (hST : S < L.duration) t,
      (L.evolution S hS hST).gradientIntegral t ≤ G) : HasEulerEvolution A L.duration := by
  refine ⟨L.duration_pos,?_⟩
  apply exists_smooth_endpoint L.duration L.duration_pos A G
  intro S hS hST
  exact ⟨L.evolution S hS hST,L.evolution_initial S hS hST,hG S hS hST⟩

end FiniteLifespan
end EulerOrdinarySobolev
