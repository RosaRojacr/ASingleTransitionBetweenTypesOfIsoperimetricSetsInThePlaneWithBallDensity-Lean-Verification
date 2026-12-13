import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C054 : ∀ l : ℝ, repB l 0 = unitDisk := @BallDensity.EB_endpoint
#print axioms C054

end ContractCheck
end BallDensity
end
