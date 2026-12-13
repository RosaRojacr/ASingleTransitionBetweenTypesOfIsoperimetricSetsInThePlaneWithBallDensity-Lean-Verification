import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C206 : @BallDensity.CrossingOrder = @referenceC206 := rfl
#print axioms C206

end ContractCheck
end BallDensity
end
