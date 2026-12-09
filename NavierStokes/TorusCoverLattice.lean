module

public import NavierStokes.CommonCoverSolve
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
open QuotientAddGroup

@[expose] public section

/-! # The lattice quotient for the common torus cover -/

noncomputable section

namespace NavierStokes.TorusCoverLattice

open CommonCoverSolve TorusInverse

/-- The integer matrix of the one-step covering map. -/
def indexHom : Frequency →+ Frequency where
  toFun := indexMap
  map_zero' := by ext <;> simp [indexMap]
  map_add' x y := by ext <;> simp [indexMap] <;> ring

/-- The quotient coordinate detecting the image of the cover matrix. -/
def residueHom : Frequency →+ ZMod 14 where
  toFun k := (k.2 : ZMod 14) - 5 * (k.1 : ZMod 14)
  map_zero' := by simp
  map_add' x y := by simp [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

/-- The additive homomorphism of the `d`-step cover. -/
def coverHom : ℕ → Frequency →+ Frequency
  | 0 => AddMonoidHom.id Frequency
  | d + 1 => indexHom.comp (coverHom d)

@[simp] theorem coverHom_apply d k :
    coverHom d k = coverIndex d k := by
  induction d with
  | zero => rfl
  | succ d ih =>
      change indexMap (coverHom d k) = _
      rw [ih]
      simp [coverIndex, Function.iterate_succ_apply']

/-- Deck-equivalent integer labels differ by an element of this lattice. -/
def coverRange (d : ℕ) : AddSubgroup Frequency := (coverHom d).range

@[simp] theorem mem_coverRange d k :
    k ∈ coverRange d ↔ ∃ n, coverIndex d n = k := by simp [coverRange, AddMonoidHom.mem_range, coverHom_apply]

/-- The distinct sheets of the `d`-step cover. -/
abbrev Sheet (d : ℕ) := Frequency ⧸ coverRange d

theorem card_sheet d : Nat.card (Sheet d) = 14 ^ d := (show (coverRange d).index = 14 ^ d by
      induction d with
      | zero =>
          simp [(show coverRange 0 = ⊤ by
              ext k
              simp [mem_coverRange, coverIndex])]
      | succ d ih =>
          have coverRange_succ (d : ℕ) :
              coverRange (d + 1) = (coverRange d).map indexHom := AddMonoidHom.range_comp indexHom (coverHom d)
          rw [coverRange_succ, AddSubgroup.index_map_of_injective _ (show Function.Injective indexHom by
              intro x y h
              have h₁ := congrArg Prod.fst h
              have h₂ := congrArg Prod.snd h
              change 3 * x.1 + x.2 = 3 * y.1 + y.2 at h₁
              change x.1 + 5 * x.2 = y.1 + 5 * y.2 at h₂
              ext <;> omega),
            ih, (show indexHom.range.index = 14 by
                rw [(show indexHom.range = residueHom.ker by
                    ext k
                    constructor
                    · rintro ⟨n, rfl⟩
                      change ((n.1 + 5 * n.2 : ℤ) : ZMod 14) -
                        5 * ((3 * n.1 + n.2 : ℤ) : ZMod 14) = 0
                      push_cast
                      calc
                        _ = -(14 : ZMod 14) * (n.1 : ZMod 14) := by ring
                        _ = 0 := by
                          have h14 : (14 : ZMod 14) = 0 := ZMod.natCast_self 14
                          rw [h14, neg_zero, zero_mul]
                    · intro hk
                      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (show ((k.2 - 5 * k.1 : ℤ) : ZMod 14) = 0 by simpa [residueHom] using hk)
                      refine ⟨(-q, k.1 + 3 * q), ?_⟩
                      change indexMap (-q, k.1 + 3 * q) = k
                      ext <;> simp [indexMap]
                      omega), AddSubgroup.index_ker,
                  residueHom.range_eq_top_of_surjective (show Function.Surjective residueHom by
                      intro z
                      refine ⟨(0, z.val), ?_⟩
                      simp [residueHom])]
                simp), pow_succ])

instance finite_sheet (d : ℕ) : Finite (Sheet d) :=
  Nat.finite_of_card_ne_zero (by rw [card_sheet]; positivity)

theorem sheet_eq_iff d k l :
    (mk k : Sheet d) = mk l ↔
      ∃ n, k = l + coverIndex d n := by simp [eq_iff_sub_mem, mem_coverRange]; grind [eq_iff_sub_mem, mem_coverRange]

end NavierStokes.TorusCoverLattice
