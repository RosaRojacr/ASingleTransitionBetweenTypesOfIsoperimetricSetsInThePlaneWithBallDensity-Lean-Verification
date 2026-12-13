import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C227 : targetC227 := @BallDensity.unit_disk_rigidity
#print axioms C227

end ContractCheck
end BallDensity
end
