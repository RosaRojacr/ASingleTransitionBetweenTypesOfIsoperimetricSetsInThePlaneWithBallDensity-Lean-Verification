import BallDensity.ContractCheck.Definitions

noncomputable section
namespace BallDensity
open Set Real Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace Interval ContDiff
namespace ContractCheck
set_option maxHeartbeats 2000000

theorem C056 : @BallDensity.profileB = @referenceC056 := rfl
#print axioms C056

end ContractCheck
end BallDensity
end
