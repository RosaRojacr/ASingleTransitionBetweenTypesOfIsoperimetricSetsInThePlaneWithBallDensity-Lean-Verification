import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C086 : @BallDensity.Ctip = @referenceC086 := rfl
#print axioms C086

end ContractCheck
end BallDensity
end
