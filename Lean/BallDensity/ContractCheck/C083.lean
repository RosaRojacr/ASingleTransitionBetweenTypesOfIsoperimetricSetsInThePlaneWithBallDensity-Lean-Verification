import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C083 : ∀ (ρ t : ℝ), 0 < ρ → t ∈ Set.Icc 0 Real.pi → volume (circularSegment ρ t) = ENNReal.ofReal (ρ ^ 2 * seg t) := @BallDensity.circularSegment_area
#print axioms C083

end ContractCheck
end BallDensity
end
