module

public import Euler.ParameterWordLocal
public import Euler.ParameterSobolevBlocks
public import Init.Core
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! Local equality preserves genuine fixed-Sobolev external derivative blocks. -/

noncomputable section

namespace EulerParameterWordGevrey

open scoped Topology

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- All inner and external word derivatives agree under equality on a neighborhood. -/
theorem block_eq_of_eventuallyEq (directions : ι → P) q {f g : P → E} {x}
    (h : f =ᶠ[𝓝 x] g) n : block directions q f n x = block directions q g n x := by
  unfold block
  apply Finset.sum_congr rfl
  intro w _
  apply (fun directions q {f g : P → E} {x : P}
      h ↦ show baseSize directions q f x = baseSize directions q g x by
      unfold baseSize
      exact Finset.sum_congr rfl (fun k _ => wordSum_eq_of_eventuallyEq directions h k)) directions q
  filter_upwards [h.iteratedFDeriv ℝ n] with y hy
  exact congrArg (fun D => D (fun j => directions (w j))) hy

end EulerParameterWordGevrey
