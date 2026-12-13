import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C064 : @BallDensity.cmvBshape = @referenceC064 := rfl
#print axioms C064

end ContractCheck
end BallDensity
end
