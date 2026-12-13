import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C082 : ∀ (ρ t : ℝ), 0 < ρ → t ∈ Set.Icc 0 Real.pi → (volume (circularSegment ρ t)).toReal = ∫ u in (ρ * Real.cos t)..ρ, 2 * Real.sqrt (ρ ^ 2 - u ^ 2) := @BallDensity.circularSegment_slice
#print axioms C082

end ContractCheck
end BallDensity
end
