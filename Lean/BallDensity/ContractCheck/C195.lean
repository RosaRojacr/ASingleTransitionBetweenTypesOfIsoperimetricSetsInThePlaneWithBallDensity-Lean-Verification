import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C195 : @BallDensity.transitionArea = @referenceC195 := rfl
#print axioms C195

end ContractCheck
end BallDensity
end
