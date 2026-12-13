import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C033 : @BallDensity.RepresentsGradient = @referenceC033 := rfl
#print axioms C033

end ContractCheck
end BallDensity
end
