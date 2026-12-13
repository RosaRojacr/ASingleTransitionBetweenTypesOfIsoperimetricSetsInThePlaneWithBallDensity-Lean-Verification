import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C038 : @BallDensity.reducedBoundary = @referenceC038 := rfl
#print axioms C038

end ContractCheck
end BallDensity
end
