module

public import NavierStokes.SharpPhysicalLoss
public import NavierStokes.LocalPhysicalCopyBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import NavierStokes.WaveEnvelopeTransport

@[expose] public section

noncomputable section
namespace NavierStokes.SharpCommonGraphJets
open Set Function Filter ProblemStatement
open PhysicalGraphBounds PhysicalWaveSum LocalPhysicalCopyBounds
open scoped ContDiff Topology

end NavierStokes.SharpCommonGraphJets
