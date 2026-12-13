import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C017 : @BallDensity.unitDisk = @referenceC017 := rfl
#print axioms C017

end ContractCheck
end BallDensity
end
