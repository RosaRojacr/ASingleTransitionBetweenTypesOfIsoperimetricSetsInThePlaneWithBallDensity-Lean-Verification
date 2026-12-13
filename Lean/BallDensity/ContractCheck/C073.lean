import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C073 : @BallDensity.circularSegment = @referenceC073 := rfl
#print axioms C073

end ContractCheck
end BallDensity
end
