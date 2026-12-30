module
public import NavierStokes.TerminalEdgeFactor
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Topology.MetricSpace.Contracting
public import NavierStokes.AxisEvaluationAlgebra
public import NavierStokes.AxisReference
public import NavierStokes.EdgeWeightJets
public import NavierStokes.FlatZeroExtension
public import NavierStokes.LeadingStress
public import NavierStokes.MomentRepair
public import NavierStokes.NaturalProfile
public import NavierStokes.ParametricKernelBounds
public import NavierStokes.ParametricRephase
public import NavierStokes.PhysicalHeatCoordinates
public import NavierStokes.RadialAlias
public import NavierStokes.SlowExpansionResidual
public import NavierStokes.SmoothMomentRepair
public import NavierStokes.UniformCone
public import NavierStokes.WeightedQuotients
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The lower weighted estimate for the actual terminal stress. -/

noncomputable section

open Set

namespace NavierStokes.TerminalEdgePaper

open TerminalEdgeFactor OutgoingTail

end NavierStokes.TerminalEdgePaper
