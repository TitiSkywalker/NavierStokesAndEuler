module

public import NavierStokes.SpacetimeEndpoint
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-!
# Endpoint limits from actual joint jets and local one-sided extensions

The input is an actual function, smooth on `t < 1`. Its full Frechet jets
vanish jointly at `(1,0)`, and it has an actual smooth local extension near
each other point of the terminal slice. The boundary tensor family and its
local uniform convergence are constructed below.
-/

noncomputable section

namespace NavierStokes.JointResidualLimits

open Set Filter
open scoped Topology ContDiff

abbrev Space := ProblemStatement.Space
abbrev SpaceTime := ProblemStatement.SpaceTime

section JointTopology

variable {ι X V : Type*} [TopologicalSpace X] [PseudoMetricSpace V]
  {p : Filter ι} [p.NeBot] {F : ι × X → V} {L : X → V}

/-- Joint convergence to boundary values forces continuity of those values.
No continuity or local-uniform convergence of the boundary map is assumed. -/
theorem continuous_of_joint_limits
    (hlim : ∀ x, Tendsto F (p ×ˢ 𝓝 x) (𝓝 (L x))) : Continuous L := by
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_prod_iff.1 ((hlim x).eventually (Metric.ball_mem_nhds (L x) (half_pos hε)) : {q | dist (F q) (L x) < ε / 2} ∈ p ×ˢ 𝓝 x)
  filter_upwards [hW] with y hy
  have hA : Tendsto (fun i => F (i, y)) p (𝓝 (L y)) :=
    (hlim y).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hU' : ∀ᶠ i in p, i ∈ U := hU
  obtain ⟨i, hiU, hi⟩ := (hU'.and (hA.eventually (Metric.ball_mem_nhds (L y) (half_pos hε)) : ∀ᶠ i in p, dist (F (i, y)) (L y) < ε / 2)).exists
  calc
    dist (L y) (L x) ≤ dist (L y) (F (i, y)) + dist (F (i, y)) (L x) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_comm] using hi) (hUW ⟨hiU, hy⟩ : dist (F (i, y)) (L x) < ε / 2)
    _ = ε := by ring

/-- Reverse joint-to-local-uniform implication, using the uniform-space
characterization of local uniform convergence. -/
theorem locallyUniform_of_joint_limits
    (hlim : ∀ x, Tendsto F (p ×ˢ 𝓝 x) (𝓝 (L x))) :
    TendstoLocallyUniformly (fun i x => F (i, x)) L p := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.2
  intro x
  exact (tendsto_right_nhds_uniformity.comp (((continuous_of_joint_limits hlim).tendsto x).comp tendsto_snd : Tendsto (fun q => L q.2) (p ×ˢ 𝓝 x) (𝓝 (L x)))).uniformity_trans
    (tendsto_left_nhds_uniformity.comp (hlim x))

end JointTopology

section ActualJets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A genuine smooth extension on a neighborhood, agreeing with the original
function on the portion of that neighborhood with `t < 1`. -/
structure OneSidedExtension (f : SpaceTime → V) (x : Space) where
  value : SpaceTime → V
  domain : Set SpaceTime
  isOpen : IsOpen domain
  mem : (1, x) ∈ domain
  smooth : ContDiffOn ℝ ∞ value domain
  agrees : EqOn value f (domain ∩ SpacetimeEndpoint.openPast 1)

def AwayExtensions (f : SpaceTime → V) : Prop :=
  ∀ x, x ≠ 0 → Nonempty (OneSidedExtension f x)

def VanishingJointJets (f : SpaceTime → V) : Prop :=
  ∀ n, Tendsto (iteratedFDeriv ℝ n f)
    (𝓝[SpacetimeEndpoint.openPast 1] ((1 : ℝ), (0 : Space))) (𝓝 0)

theorem past_filter (x : Space) :
    𝓝[SpacetimeEndpoint.openPast 1] ((1 : ℝ), x) = (𝓝[<] (1 : ℝ)) ×ˢ 𝓝 x := by simp [SpacetimeEndpoint.openPast, nhdsWithin_prod_eq, nhdsWithin_univ]

theorem OneSidedExtension.eventuallyEq {f : SpaceTime → V} {x}
    (e : OneSidedExtension f x) :
    f =ᶠ[𝓝[SpacetimeEndpoint.openPast 1] (1, x)] e.value := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (e.isOpen.mem_nhds e.mem)] with z hz he
  exact (e.agrees ⟨he, hz⟩).symm

theorem OneSidedExtension.jet_tendsto {f : SpaceTime → V} {x}
    (e : OneSidedExtension f x) n :
    Tendsto (iteratedFDeriv ℝ n f) (𝓝[SpacetimeEndpoint.openPast 1] (1, x))
      (𝓝 (iteratedFDeriv ℝ n e.value (1, x))) := by
  exact (((e.smooth.contDiffAt (e.isOpen.mem_nhds e.mem) : ContDiffAt ℝ ∞ e.value (1, x)).iteratedFDeriv_right (by exact_mod_cast (le_top : 0 + (n : ℕ∞) ≤ ⊤)) : ContDiffAt ℝ 0 (iteratedFDeriv ℝ n e.value) (1, x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (((fun {f : SpaceTime → V} {x : Space}
      e n ↦ show iteratedFDeriv ℝ n f =ᶠ[𝓝[SpacetimeEndpoint.openPast 1] (1, x)]
        iteratedFDeriv ℝ n e.value by
        filter_upwards [(e.eventuallyEq.iteratedFDerivWithin (𝕜 := ℝ) n), self_mem_nhdsWithin] with z hz hp
        simpa [iteratedFDerivWithin_of_isOpen n (SpacetimeEndpoint.openPast_isOpen 1) hp] using hz) e) n).symm

/-- One family of tensors, selected from actual extensions away from zero.
At the origin each tensor is explicitly zero. -/
noncomputable def boundaryLimits (f : SpaceTime → V) (hext : AwayExtensions f)
    (x : Space) : FormalMultilinearSeries ℝ SpaceTime V := by
  classical
  exact if hx : x = 0 then 0 else
    ftaylorSeries ℝ (Classical.choice (hext x hx)).value (1, x)

@[simp] theorem boundaryLimits_zero (f : SpaceTime → V) hext n :
    boundaryLimits f hext 0 n = 0 := by
  simp [boundaryLimits]

theorem boundaryLimits_joint {f : SpaceTime → V} (hzero : VanishingJointJets f)
    hext n (x : Space) :
    Tendsto (iteratedFDeriv ℝ n f) (𝓝[SpacetimeEndpoint.openPast 1] (1, x))
      (𝓝 (boundaryLimits f hext x n)) := by
  by_cases hx : x = 0
  · subst x
    simpa [boundaryLimits_zero] using hzero n
  · simp [boundaryLimits, dite_eq_right hx]
    exact (Classical.choice (hext x hx)).jet_tendsto n

end ActualJets

end NavierStokes.JointResidualLimits
